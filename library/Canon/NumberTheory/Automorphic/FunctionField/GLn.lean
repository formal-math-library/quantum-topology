import Canon.NumberTheory.GlobalField.Adele
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

open Matrix
open scoped RestrictedProduct Valued

noncomputable section

namespace Matrix

variable {ι : Type*} (R : Type*) [Ring R]

/-- `M_S`: the matrices supported on `S × Sᶜ`, the additive group of the unipotent radical
`1 + M_S` of the parabolic `P_S` stabilising the coordinate subspace spanned by `S`.
See more: laumon-1987-fourier-weil, §3.1.2, unnumbered (introducing L_0(GL_n(A)/GL_n(K),chi)).
Catalogue: rt-def-space-cuspidal-automorphic-forms. -/
def offBlock (S : Set ι) : AddSubgroup (Matrix ι ι R) where
  carrier := {X | ∀ i j, ¬(i ∈ S ∧ j ∉ S) → X i j = 0}
  add_mem' hX hY i j h := by rw [add_apply, hX i j h, hY i j h, add_zero]
  zero_mem' _ _ _ := rfl
  neg_mem' hX i j h := by rw [neg_apply, hX i j h, neg_zero]

end Matrix

namespace Matrix.GeneralLinearGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The standard parabolic of block type `b`: invertible matrices with `g i j = 0` if `b j < b i`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-borel-subgroup-parabolic-subgroups-gl-n. -/
def blockTriangularSubgroup {α : Type*} [LinearOrder α] (b : ι → α) : Subgroup (GL ι R) where
  carrier := {g | (g : Matrix ι ι R).BlockTriangular b}
  mul_mem' {g h} hg hh := by
    change ((g * h : GL ι R) : Matrix ι ι R).BlockTriangular b
    rw [Units.val_mul]; exact hg.mul hh
  one_mem' := by
    change ((1 : GL ι R) : Matrix ι ι R).BlockTriangular b
    rw [Units.val_one]; exact blockTriangular_one
  inv_mem' {g} hg := by
    change ((g⁻¹ : GL ι R) : Matrix ι ι R).BlockTriangular b
    have : Invertible (g : Matrix ι ι R) := ⟨_, g.inv_val, g.val_inv⟩
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular hg

variable (ι R) [LinearOrder ι]

/-- The Borel subgroup `B` of upper triangular invertible matrices.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-borel-subgroup-parabolic-subgroups-gl-n. -/
def borel : Subgroup (GL ι R) := blockTriangularSubgroup (id : ι → ι)

/-- The maximal torus `T ⊆ B` of diagonal invertible matrices: upper and lower triangular.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-borel-subgroup-parabolic-subgroups-gl-n. -/
def diagonalTorus : Subgroup (GL ι R) :=
  borel ι R ⊓ blockTriangularSubgroup (OrderDual.toDual : ι → ιᵒᵈ)

/-- The maximal parabolic `P ⊆ GL_n` of type `(n - 1, 1)` containing `P_1 = [[g, h], [0, 1]]`:
the last row is `(0, …, 0, *)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-borel-subgroup-parabolic-subgroups-gl-n. -/
def lastRowParabolic (n : ℕ) : Subgroup (GL (Fin n) R) :=
  blockTriangularSubgroup (fun i : Fin n => decide ((i : ℕ) + 1 = n))

variable {ι R}

/-- The unipotent element `1 + X` of `P_S` for `X ∈ M_S`, with inverse `1 - X` (`X² = 0`).
See more: laumon-1987-fourier-weil, §3.1.2, unnumbered (introducing L_0(GL_n(A)/GL_n(K),chi)).
Catalogue: rt-def-space-cuspidal-automorphic-forms. -/
def offBlockUnipotent (S : Set ι) (X : offBlock R S) : GL ι R :=
  have hm : ∀ i j, ¬(i ∈ S ∧ j ∉ S) → (X : Matrix ι ι R) i j = 0 := X.2
  have hX : (X : Matrix ι ι R) * X = 0 := by
    ext i j
    rw [mul_apply, zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ S
    · rw [hm i l (fun h => h.2 hl), zero_mul]
    · rw [hm l j (fun h => hl h.1), mul_zero]
  ⟨1 + X, 1 - X, by rw [add_mul, one_mul, mul_sub, mul_one, hX, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hX, add_zero, add_sub_cancel_right]⟩

end Matrix.GeneralLinearGroup

namespace FunctionField

open Matrix.GeneralLinearGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `δ`-twisted integral points of `GL_n(K_x)`, for an arbitrary unit `δ ∈ K_x^×` (a twist
by any divisor at `x`; nothing ties `δ` to `Ω`): the `g ∈ GL_n(K_x)` with `g i j ∈ δ^{j - i} O_x`.
A monoid, not a group; `δ = 1` gives the untwisted `GL_n(K_x) ∩ Mat_n(O_x)`. The source's
`GL^J_n(K_x)^+`, in the trivialisation of `Ω_{K_x}` by a fixed rational differential `ω` (the
entry `A_{ij} = g i j ω^{j - i}` lies in `Ω^{j-i}_{O_x}`), is the value at a `δ` with
`δ O_x ω = Ω_{O_x}`; such a `δ` is unique up to `O_x^×`, and the value is independent of that
choice.
See more: fgkv-geometric-whittaker, §4.1, unnumbered (p. 15).
Catalogue: rt-not-gl-j-n-gl-j-n-integral-adelic-points. -/
def Place.twistedIntegralGL (n : ℕ) (x : Place k F) (δ : x.Completionˣ) :
    Submonoid (GL (Fin n) x.Completion) where
  carrier := {g | ∀ i j : Fin n,
    ((δ ^ (((i : ℕ) : ℤ) - (j : ℕ)) : x.Completionˣ) : x.Completion) * g i j ∈ x.integers}
  one_mem' i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  mul_mem' {g h} hg hh i j := by
    change _ * ((g : Matrix (Fin n) (Fin n) x.Completion) * h) i j ∈ x.integers
    rw [mul_apply, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    have r : ∀ a b c d : x.Completion, a * b * (c * d) = a * c * (b * d) := fun _ _ _ _ => by ring
    rw [← sub_add_sub_cancel ((i : ℕ) : ℤ) (l : ℕ) (j : ℕ), zpow_add, Units.val_mul, r]
    exact mul_mem (hg i l) (hh l j)

/-- The `δ`-twisted integral points of `GL_n(A)`, for an arbitrary idèle `δ` (a twist by any
divisor; nothing ties `δ` to `Ω`): the adelic matrices whose component at every place `x` lies in
`Place.twistedIntegralGL n x δ_x`. As `δ_x ∈ O_x^×` for almost all `x`, this is the restricted
product of the local monoids. The source's `GL^J_n(A)^+` is the value at an idèle `δ` with
`δ_x O_x ω = Ω_{O_x}` at every `x`, for a fixed rational differential `ω`; such a `δ` is unique
up to `O_x^×` at each place, and the value is independent of that choice.
See more: fgkv-geometric-whittaker, §4.1, unnumbered (p. 15).
Catalogue: rt-not-gl-j-n-gl-j-n-integral-adelic-points. -/
def twistedIntegralAdelicGL (n : ℕ) (δ : (AdeleRing k F)ˣ) :
    Submonoid (GL (Fin n) (AdeleRing k F)) :=
  ⨅ x : Place k F, (x.twistedIntegralGL n
    (Units.map (RestrictedProduct.evalMonoidHom (fun y : Place k F => y.Completion) x) δ)).comap
    (GeneralLinearGroup.map (RestrictedProduct.evalRingHom (fun y : Place k F => y.Completion) x))

variable (k F)

/-- An adelic matrix is rational (a point of `Mat(K)` in `Mat(A)`): at every place it is the
image of one matrix over `F`.
See more: laumon-1987-fourier-weil, §3.1.2, unnumbered (introducing L_0(GL_n(A)/GL_n(K),chi)).
Catalogue: rt-def-space-cuspidal-automorphic-forms. -/
def IsRationalMatrix {ι : Type*} (X : Matrix ι ι (AdeleRing k F)) : Prop :=
  ∃ γ : Matrix ι ι F, ∀ i j (x : Place k F), X i j x = (γ i j : x.Completion)

variable (E : Type*) [Field E] (n : ℕ)

/-- `L_0(GL_n(A)/GL_n(K), χ)`: the `f : GL_n(A) → E` that are (i) right `GL_n(K)`-invariant,
(ii) left invariant under an open subgroup, (iii) of central character `χ`, and (iv) cuspidal:
for each two-block parabolic `P_S` and `g`, `X ↦ f(g(1 + X))` on `M_S(A)` lies in the span of the
`ψ - ψ(· + Y)`, `ψ` locally constant and `M_S(K)`-invariant (its constant term vanishes).
See more: laumon-1987-fourier-weil, §3.1.2, unnumbered (introducing L_0(GL_n(A)/GL_n(K),chi)).
See more: laumon-1987-fourier-weil, §3.1.2, unnumbered.
Catalogue: rt-def-space-cuspidal-automorphic-forms, rt-def-cuspidal-automorphic-representation-4. -/
def cuspidalAutomorphicForms (χ : (AdeleRing k F)ˣ →* Eˣ) :
    Submodule E (GL (Fin n) (AdeleRing k F) → E) where
  carrier := {f |
    (∀ g γ : GL (Fin n) (AdeleRing k F),
      IsRationalMatrix k F (γ : Matrix (Fin n) (Fin n) (AdeleRing k F)) → f (g * γ) = f g) ∧
    (∃ H : Subgroup (GL (Fin n) (AdeleRing k F)),
      IsOpen (H : Set (GL (Fin n) (AdeleRing k F))) ∧ ∀ h ∈ H, ∀ g, f (h * g) = f g) ∧
    (∀ z g, f (GeneralLinearGroup.scalar (Fin n) z * g) = (χ z : E) * f g) ∧
    ∀ S : Set (Fin n), S.Nonempty → Sᶜ.Nonempty → ∀ g,
      (fun X => f (g * offBlockUnipotent S X)) ∈ Submodule.span E
        {φ : offBlock (AdeleRing k F) S → E | ∃ (ψ : offBlock (AdeleRing k F) S → E)
          (Y : offBlock (AdeleRing k F) S), IsLocallyConstant ψ ∧
          (∀ X Z : offBlock (AdeleRing k F) S,
            IsRationalMatrix k F (Z : Matrix (Fin n) (Fin n) (AdeleRing k F)) →
            ψ (X + Z) = ψ X) ∧ φ = fun X => ψ X - ψ (X + Y)}}
  zero_mem' := ⟨fun _ _ _ => rfl, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩,
    fun _ _ => (mul_zero _).symm, fun _ _ _ _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro f f' ⟨r, ⟨H, hH, s⟩, c, u⟩ ⟨r', ⟨H', hH', s'⟩, c', u'⟩
    refine ⟨fun g γ hγ => ?_, ⟨H ⊓ H', hH.inter hH', fun h hh g => ?_⟩, fun z g => ?_,
      fun S h1 h2 g => Submodule.add_mem _ (u S h1 h2 g) (u' S h1 h2 g)⟩
    · simp only [Pi.add_apply, r g γ hγ, r' g γ hγ]
    · simp only [Pi.add_apply, s h hh.1 g, s' h hh.2 g]
    · simp only [Pi.add_apply, c z g, c' z g, mul_add]
  smul_mem' := by
    rintro a f ⟨r, ⟨H, hH, s⟩, c, u⟩
    refine ⟨fun g γ hγ => ?_, ⟨H, hH, fun h hh g => ?_⟩, fun z g => ?_,
      fun S h1 h2 g => Submodule.smul_mem _ a (u S h1 h2 g)⟩
    · simp only [Pi.smul_apply, r g γ hγ]
    · simp only [Pi.smul_apply, s h hh g]
    · simp only [Pi.smul_apply, c z g, smul_eq_mul]; ring

end FunctionField

end
