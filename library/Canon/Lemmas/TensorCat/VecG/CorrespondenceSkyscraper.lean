/-
The braided skyscraper category of the correspondence space of a torus.
-/
import Canon.Lemmas.TensorCat.VecG.BraidedSkyscraper
import Canon.Lemmas.TensorCat.VecG.TwistedSkyscraper

/-!
# A model of the braided skyscraper category of the correspondence space

Let `T = t / Π` be a torus with a twisting `⟨·,·⟩`, weight lattice `Λ` and a refinement `B` of
the twisting.  On `t × Λ` the function `E((ξ, λ), (ξ', λ')) = 2 (λ'(ξ) - B(ξ', ξ))` is
biadditive, takes even integer values on the diagonal lattice `{(π, τ(π))}`, and
`E(d, p) + E(p, d)` is an even integer for `d` in the diagonal lattice.  With a section `s` of
the projection to the correspondence space `C = (t × Λ) / Π`, of defect
`κ(x, y) = s(x) + s(y) - s(x + y)`, the functions

`ω(x, y, z) = exp (π i E(s(x), κ(y, z)))`, `c(x, y) = exp (π i E(s(x), s(y)))`

are therefore an abelian 3-cocycle of `C`, and `c(x, x)` is the ribbon function
`exp (π i (2 λ(ξ) - ⟨ξ, ξ⟩))`.  Writing `ξ_x` for the component in `t` of `s(x)`, a lift of the
image of `x` in the torus, the associativity constraint is `exp (2 π i B(ξ_x, ξ_y + ξ_z - ξ_{y+z}))`,
which differs from the associativity constraint of the twisted skyscraper category of the torus
at these lifts, `exp (π i (B(ξ_x + ξ_y - ξ_{x+y}, ξ_z) + B(ξ_x, ξ_y + ξ_z - ξ_{y+z})))`, by the
coboundary of `exp (π i B(ξ_x, ξ_y))`: the tensor product is the convolution twisted by the
line bundle of the torus, pulled back to `C`.

* `TwistedSkyscraper.corrCocycle`: this abelian 3-cocycle.
* `TwistedSkyscraper.corrCocycle_braid_self`: its quadratic function is the ribbon function.
* `TwistedSkyscraper.correspondenceModel`: the vector spaces graded by `C` with this
  associativity constraint and braiding, a correspondence skyscraper category: in the
  trivialisations at lifts the braiding is `exp (π i (2 ν(ξ) - ⟨ξ, η⟩))`, a continuous function.
* `TwistedSkyscraper.corrFusion`, `TwistedSkyscraper.corrFusion_assoc`: morphisms from the
  skyscraper at `x + y` to the product of the skyscrapers at `x` and `y` in which the
  associativity constraint is that of the torus.
-/

universe w

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TwistedSkyscraper

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Submodule ℤ V} {τ : Twisting L} (b : τ.Refinement)

/-- The exponent of the bicharacter of `t × Λ`: `2 (λ'(ξ) - B(ξ', ξ))`. -/
def corrExp (p p' : V × weightLattice L) : ℝ :=
  2 * ((p'.2 : Module.Dual ℝ V) p.1 - b.toBilin p'.1 p.1)

/-- On the diagonal lattice the exponent takes even integer values. -/
theorem corrExp_diag_diag {d d' : V × weightLattice L} (hd : d ∈ diagonalLattice τ)
    (hd' : d' ∈ diagonalLattice τ) : ∃ n : ℤ, corrExp b d d' = 2 * n := by
  obtain ⟨π, rfl⟩ := hd
  obtain ⟨π', rfl⟩ := hd'
  obtain ⟨m, hm⟩ := τ.integral π' π'.2 π π.2
  obtain ⟨k, hk⟩ := b.integral π' π'.2 π π.2
  refine ⟨m - k, ?_⟩
  show 2 * (τ.form (π' : V) (π : V) - b.toBilin (π' : V) (π : V)) = 2 * ((m - k : ℤ) : ℝ)
  rw [hm, hk]
  push_cast
  ring

/-- The exponent is symmetric up to even integers when one argument is in the diagonal
lattice. -/
theorem corrExp_diag_symm {d : V × weightLattice L} (hd : d ∈ diagonalLattice τ)
    (p : V × weightLattice L) : ∃ n : ℤ, corrExp b d p + corrExp b p d = 2 * n := by
  obtain ⟨π, rfl⟩ := hd
  obtain ⟨m, hm⟩ := p.2.2 π π.2
  refine ⟨m, ?_⟩
  have h := b.symmetrize (π : V) p.1
  show 2 * ((p.2 : Module.Dual ℝ V) (π : V) - b.toBilin p.1 (π : V)) +
    2 * (τ.form (π : V) p.1 - b.toBilin (π : V) p.1) = 2 * (m : ℝ)
  rw [hm]
  linarith

variable (τ) in
/-- A lift of a point of the correspondence space. -/
noncomputable def corrSec (x : CorrespondenceSpace τ) : V × weightLattice L := Quotient.out x

variable (τ) in
/-- The defect of additivity of the section. -/
noncomputable def corrDefect (x y : CorrespondenceSpace τ) : V × weightLattice L :=
  corrSec τ x + corrSec τ y - corrSec τ (x + y)

/-- The defect of additivity of the section lies in the diagonal lattice. -/
theorem corrDefect_mem (x y : CorrespondenceSpace τ) : corrDefect τ x y ∈ diagonalLattice τ := by
  have h : ((corrDefect τ x y : V × weightLattice L) : CorrespondenceSpace τ) = 0 := by
    rw [corrDefect, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
    simp only [corrSec, QuotientAddGroup.out_eq', sub_self]
  exact (QuotientAddGroup.eq_zero_iff _).1 h

/-- The exponent of the braiding: `E(s(x), s(y))`. -/
noncomputable def corrBraidExp (x y : CorrespondenceSpace τ) : ℝ :=
  corrExp b (corrSec τ x) (corrSec τ y)

/-- The exponent of the associativity constraint: `E(s(x), κ(y, z))`. -/
noncomputable def corrAssocExp (x y z : CorrespondenceSpace τ) : ℝ :=
  corrExp b (corrSec τ x) (corrDefect τ y z)

/-- The exponents of the associativity constraint satisfy the cocycle equation up to an even
integer. -/
theorem corrAssocExp_cocycle (x y z t : CorrespondenceSpace τ) :
    ∃ n : ℤ, corrAssocExp b (x + y) z t + corrAssocExp b x y (z + t) =
      corrAssocExp b x y z + corrAssocExp b x (y + z) t + corrAssocExp b y z t + 2 * n := by
  obtain ⟨n, hn⟩ := corrExp_diag_diag b (corrDefect_mem x y) (corrDefect_mem z t)
  refine ⟨-n, ?_⟩
  have h2 : corrSec τ (y + (z + t)) = corrSec τ (y + z + t) := by rw [add_assoc]
  simp only [corrAssocExp, corrExp, corrDefect, h2, Prod.fst_add, Prod.fst_sub, Prod.snd_add,
    Prod.snd_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply] at hn ⊢
  push_cast
  linarith

/-- The first hexagon equation for the exponents. -/
theorem corrExp_hexagon_forward (x y z : CorrespondenceSpace τ) :
    corrAssocExp b y z x + corrBraidExp b x (y + z) + corrAssocExp b x y z =
      corrBraidExp b x z + corrAssocExp b y x z + corrBraidExp b x y := by
  have h : corrSec τ (z + x) = corrSec τ (x + z) := by rw [add_comm]
  simp only [corrAssocExp, corrBraidExp, corrExp, corrDefect, h, Prod.fst_add, Prod.fst_sub,
    Prod.snd_add, Prod.snd_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- The second hexagon equation for the exponents, up to an even integer. -/
theorem corrExp_hexagon_reverse (x y z : CorrespondenceSpace τ) :
    ∃ n : ℤ, -corrAssocExp b z x y + corrBraidExp b (x + y) z + -corrAssocExp b x y z =
      corrBraidExp b x z + -corrAssocExp b x z y + corrBraidExp b y z + 2 * n := by
  obtain ⟨n, hn⟩ := corrExp_diag_symm b (corrDefect_mem x y) (corrSec τ z)
  refine ⟨-n, ?_⟩
  have h : corrSec τ (z + y) = corrSec τ (y + z) := by rw [add_comm]
  simp only [corrAssocExp, corrBraidExp, corrExp, corrDefect, h, Prod.fst_add, Prod.fst_sub,
    Prod.snd_add, Prod.snd_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply] at hn ⊢
  push_cast
  linarith

/-- The unit `exp (π i s)` of the complex numbers. -/
noncomputable def expPi (s : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I * (s : ℂ))) (Complex.exp_ne_zero _)

/-- The units `exp (π i s)` multiply as the exponents add. -/
theorem expPi_add (s t : ℝ) : expPi (s + t) = expPi s * expPi t := by
  apply Units.ext
  simp only [expPi, Units.val_mul, Units.val_mk0, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add]

/-- The inverse of the unit `exp (π i s)`. -/
theorem expPi_neg (s : ℝ) : expPi (-s) = (expPi s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← expPi_add, neg_add_cancel]
  apply Units.ext
  simp [expPi]

/-- The units `exp (π i s)` and `exp (π i t)` agree when `s - t` is an even integer. -/
theorem expPi_eq_of_eq_add {s t : ℝ} (n : ℤ) (h : s = t + 2 * n) : expPi s = expPi t := by
  apply Units.ext
  show Complex.exp _ = Complex.exp _
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [h]
  push_cast
  ring

/-- The associativity constraint of the correspondence space, written multiplicatively. -/
noncomputable def corrAssocFun (x y z : Multiplicative (CorrespondenceSpace τ)) : ℂˣ :=
  expPi (corrAssocExp b x.toAdd y.toAdd z.toAdd)

/-- The braiding of the correspondence space, written multiplicatively. -/
noncomputable def corrBraidFun (x y : Multiplicative (CorrespondenceSpace τ)) : ℂˣ :=
  expPi (corrBraidExp b x.toAdd y.toAdd)

/-- The associativity constraint and the braiding of the correspondence space are an abelian
3-cocycle. -/
theorem isAbelianMulCocycle₃_corr : IsAbelianMulCocycle₃ (corrAssocFun b) (corrBraidFun b) := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · obtain ⟨n, hn⟩ := corrAssocExp_cocycle b g₁.toAdd g₂.toAdd g₃.toAdd g₄.toAdd
    simp only [corrAssocFun, toAdd_mul, ← expPi_add]
    exact expPi_eq_of_eq_add n hn
  · simp only [corrAssocFun, corrBraidFun, toAdd_mul, ← expPi_add]
    exact congrArg expPi (corrExp_hexagon_forward b g₁.toAdd g₂.toAdd g₃.toAdd)
  · obtain ⟨n, hn⟩ := corrExp_hexagon_reverse b g₁.toAdd g₂.toAdd g₃.toAdd
    simp only [corrAssocFun, corrBraidFun, toAdd_mul, ← expPi_neg, ← expPi_add]
    exact expPi_eq_of_eq_add n hn

/-- The abelian 3-cocycle of the correspondence space. -/
noncomputable def corrCocycle :
    mulAbelianCocycles₃ (Multiplicative (CorrespondenceSpace τ)) ℂˣ :=
  ⟨(corrAssocFun b, corrBraidFun b), isAbelianMulCocycle₃_corr b⟩

/-- The quadratic function of the abelian 3-cocycle of the correspondence space is the ribbon
function. -/
theorem corrCocycle_braid_self (x : CorrespondenceSpace τ) :
    ((corrCocycle b).1.2 (Multiplicative.ofAdd x) (Multiplicative.ofAdd x) : ℂ) =
      ribbonFunction τ x := by
  have h := b.symmetrize (Quotient.out x).1 (Quotient.out x).1
  show Complex.exp (Real.pi * Complex.I *
      ((2 * (((Quotient.out x).2 : Module.Dual ℝ V) (Quotient.out x).1 -
        b.toBilin (Quotient.out x).1 (Quotient.out x).1) : ℝ) : ℂ)) =
    Complex.exp (Real.pi * Complex.I *
      ((2 * ((Quotient.out x).2 : Module.Dual ℝ V) (Quotient.out x).1 -
        τ.form (Quotient.out x).1 (Quotient.out x).1 : ℝ) : ℂ))
  congr 3
  linarith

/-- The exponent of the associativity constraint is `2 B(ξ_x, ξ_y + ξ_z - ξ_{y+z})`, where `ξ`
is the component in `t` of the section. -/
theorem corrAssocExp_eq (x y z : CorrespondenceSpace τ) :
    corrAssocExp b x y z =
      2 * b.toBilin (corrSec τ x).1
        ((corrSec τ y).1 + (corrSec τ z).1 - (corrSec τ (y + z)).1) := by
  obtain ⟨π, hπ⟩ := corrDefect_mem (τ := τ) y z
  have h1 : (corrSec τ y).1 + (corrSec τ z).1 - (corrSec τ (y + z)).1 = (π : V) :=
    (congrArg Prod.fst hπ).symm
  have h := b.symmetrize (π : V) (corrSec τ x).1
  rw [corrAssocExp, ← hπ, h1]
  show 2 * (τ.form (π : V) (corrSec τ x).1 - b.toBilin (π : V) (corrSec τ x).1) =
    2 * b.toBilin (corrSec τ x).1 (π : V)
  linarith

open TensorCat TensorCat.VecG

/-- The skyscraper of the model at a point of the correspondence space. -/
noncomputable abbrev corrSky (x : CorrespondenceSpace τ) :
    VecG ℂ (mulAbelianCocycles₃.toCocycle (corrCocycle b)) :=
  single ℂ (mulAbelianCocycles₃.toCocycle (corrCocycle b)) (Multiplicative.ofAdd x)

/-- The morphism from the skyscraper at `x + y` to the product of the skyscrapers at `x` and
`y` with the coordinate `exp (-π i B(ξ_x, ξ_y))`. -/
noncomputable def corrFusion (x y : CorrespondenceSpace τ) :
    corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y :=
  ofMat (fun _ _ => Complex.exp (-(Real.pi * Complex.I *
    ((b.toBilin (corrSec τ x).1 (corrSec τ y).1 : ℝ) : ℂ)))) (fun _ _ h => absurd rfl h)

/-- These morphisms are not zero. -/
theorem corrFusion_ne_zero (x y : CorrespondenceSpace τ) : corrFusion b x y ≠ 0 := fun h =>
  Complex.exp_ne_zero _ (congrArg (fun f => mat f PUnit.unit (PUnit.unit, PUnit.unit)) h)

/-- The morphism between the skyscrapers at two equal points given by the equality has the
matrix `1`. -/
theorem mat_eqToHom_corrSky {s t : CorrespondenceSpace τ} (h : s = t)
    (e : corrSky b s = corrSky b t) : mat (eqToHom e) PUnit.unit PUnit.unit = 1 := by
  subst h
  rfl

/-- In the morphisms `corrFusion` the associativity constraint of the model is that of the
twisted skyscraper category of the torus at the lifts `ξ_x`, `ξ_y`, `ξ_z`, `ξ_{x+y}`, `ξ_{y+z}`:
the scalar `exp (π i (B(ξ_x + ξ_y - ξ_{x+y}, ξ_z) + B(ξ_x, ξ_y + ξ_z - ξ_{y+z})))`. -/
theorem corrFusion_assoc (x y z : CorrespondenceSpace τ)
    (e : corrSky b (x + y + z) = corrSky b (x + (y + z))) :
    corrFusion b (x + y) z ≫ (corrFusion b x y ▷ corrSky b z) ≫
        (α_ (corrSky b x) (corrSky b y) (corrSky b z)).hom =
      Complex.exp (Real.pi * Complex.I *
          ((b.toBilin ((corrSec τ x).1 + (corrSec τ y).1 - (corrSec τ (x + y)).1)
              (corrSec τ z).1 +
            b.toBilin (corrSec τ x).1
              ((corrSec τ y).1 + (corrSec τ z).1 - (corrSec τ (y + z)).1) : ℝ) : ℂ)) •
        (eqToHom e ≫ corrFusion b x (y + z) ≫ (corrSky b x ◁ corrFusion b y z)) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have hL : ∀ f : PUnit.{1} × PUnit.{1} → ℂ, ∑ j, f j = f (PUnit.unit, PUnit.unit) :=
    fun f => Fintype.sum_subsingleton f _
  have hR : ∀ f : PUnit.{1} → ℂ, ∑ j, f j = f PUnit.unit := fun f => Fintype.sum_subsingleton f _
  have hLL : ∀ f : (PUnit.{1} × PUnit.{1}) × PUnit.{1} → ℂ,
      ∑ j, f j = f ((PUnit.unit, PUnit.unit), PUnit.unit) := fun f => Fintype.sum_subsingleton f _
  rw [mat_smul_apply, mat_comp_apply, mat_comp_apply]
  refine (hL _).trans (Eq.trans ?_ (congrArg (fun t => _ * t) (hR _)).symm)
  rw [mat_comp_apply, mat_comp_apply]
  refine (congrArg (fun t => _ * t) (hLL _)).trans
    (Eq.trans ?_ (congrArg (fun t => _ * (_ * t)) (hL _)).symm)
  rw [mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, if_pos rfl, if_pos rfl, if_pos rfl,
    mat_eqToHom_corrSky b (add_assoc x y z) e, one_mul]
  change Complex.exp (-(Real.pi * Complex.I *
        ((b.toBilin (corrSec τ (x + y)).1 (corrSec τ z).1 : ℝ) : ℂ))) *
      (Complex.exp (-(Real.pi * Complex.I *
          ((b.toBilin (corrSec τ x).1 (corrSec τ y).1 : ℝ) : ℂ))) *
        Complex.exp (Real.pi * Complex.I * ((corrAssocExp b x y z : ℝ) : ℂ))) =
    Complex.exp (Real.pi * Complex.I *
        ((b.toBilin ((corrSec τ x).1 + (corrSec τ y).1 - (corrSec τ (x + y)).1)
            (corrSec τ z).1 +
          b.toBilin (corrSec τ x).1
            ((corrSec τ y).1 + (corrSec τ z).1 - (corrSec τ (y + z)).1) : ℝ) : ℂ)) *
      (Complex.exp (-(Real.pi * Complex.I *
          ((b.toBilin (corrSec τ x).1 (corrSec τ (y + z)).1 : ℝ) : ℂ))) *
        Complex.exp (-(Real.pi * Complex.I *
          ((b.toBilin (corrSec τ y).1 (corrSec τ z).1 : ℝ) : ℂ))))
  rw [corrAssocExp_eq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  push_cast
  ring

/-! ### The model -/

/-- The component in `t` of the lift of a point lies over its image in the torus. -/
theorem mk_corrSec_fst (x : CorrespondenceSpace τ) :
    (((corrSec τ x).1 : V) : V ⧸ L.toAddSubgroup) = toTorus τ x := by
  conv_rhs => rw [← QuotientAddGroup.out_eq' x]
  rfl

/-- The element of the lattice by which a lift in `t` differs from that of the section. -/
noncomputable def corrLiftDiff {ξ : V} {x : CorrespondenceSpace τ}
    (h : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x) : L :=
  ⟨ξ - (corrSec τ x).1, by
    refine (QuotientAddGroup.eq_zero_iff (N := L.toAddSubgroup) _).1 ?_
    rw [QuotientAddGroup.mk_sub, mk_corrSec_fst, h, sub_self]⟩

/-- The coordinate at the lift `(ξ, η)` of the morphism with the matrix `1`. -/
noncomputable def corrFactor {ξ η : V} {x y : CorrespondenceSpace τ}
    (_hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (_hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    ((b.multExp (ξ - (corrSec τ x).1) (η - (corrSec τ y).1) (corrSec τ x).1 (corrSec τ y).1 +
      b.toBilin (corrSec τ x).1 (corrSec τ y).1 : ℝ) : ℂ))

/-- The factor is the multiplier at the lift of the section times `exp (π i B(ξ_x, ξ_y))`. -/
theorem corrFactor_eq {ξ η : V} {x y : CorrespondenceSpace τ}
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y) :
    corrFactor b hξ hη =
      b.multiplier (corrLiftDiff hξ, corrLiftDiff hη) ((corrSec τ x).1, (corrSec τ y).1) *
        Complex.exp (Real.pi * Complex.I *
          ((b.toBilin (corrSec τ x).1 (corrSec τ y).1 : ℝ) : ℂ)) := by
  rw [b.multiplier_eq, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  rfl

/-- The matrix of a morphism from the skyscraper at `x + y` to the product of those at `x` and
`y`. -/
noncomputable def corrEntry (x y : CorrespondenceSpace τ) :
    (corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y) ≃ₗ[ℂ] ℂ where
  toFun φ := mat φ PUnit.unit (PUnit.unit, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ofMat (fun _ _ => c) (fun _ _ h => absurd rfl h)
  left_inv φ := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
    rfl
  right_inv c := rfl

/-- The trivialisation of the model at a lift of a pair of points. -/
noncomputable def corrMul (x y : CorrespondenceSpace τ) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y) :
    (corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y) ≃ₗ[ℂ] b.fibre (ξ, η) :=
  (corrEntry b x y).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ (corrFactor b hξ hη) (Complex.exp_ne_zero _)).trans
      (b.fibreEquiv (ξ, η)).symm)

/-- The values of the trivialisation of the model. -/
theorem corrMul_apply (x y : CorrespondenceSpace τ) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y)
    (φ : corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y) (g : L × L) :
    (corrMul b x y ξ η hξ hη φ).1 g =
      b.multiplier g (ξ, η) * (corrFactor b hξ hη * mat φ PUnit.unit (PUnit.unit, PUnit.unit)) :=
  rfl

/-- The value at `0` of the trivialisation of the model. -/
theorem corrMul_apply_zero (x y : CorrespondenceSpace τ) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y)
    (φ : corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y) :
    (corrMul b x y ξ η hξ hη φ).1 0 =
      corrFactor b hξ hη * mat φ PUnit.unit (PUnit.unit, PUnit.unit) := by
  rw [corrMul_apply, b.multiplier_zero, one_mul]

/-- The trivialisations of the model at two lifts differ by the action of the lattice. -/
theorem corrMul_translate (x y : CorrespondenceSpace τ) (ξ η : V) (g : L × L)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y)
    (hξ' : ((ξ + g.1 : V) : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη' : ((η + g.2 : V) : V ⧸ L.toAddSubgroup) = toTorus τ y)
    (φ : corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y) :
    (corrMul b x y (ξ + g.1) (η + g.2) hξ' hη' φ).1 0 = (corrMul b x y ξ η hξ hη φ).1 g := by
  rw [corrMul_apply_zero, corrMul_apply, ← mul_assoc]
  congr 1
  have h1 : (corrLiftDiff hξ', corrLiftDiff hη') = (corrLiftDiff hξ, corrLiftDiff hη) + g := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show ξ + (g.1 : V) - (corrSec τ x).1 = ξ - (corrSec τ x).1 + (g.1 : V)
      abel
    · show η + (g.2 : V) - (corrSec τ y).1 = η - (corrSec τ y).1 + (g.2 : V)
      abel
  have h2 : ((corrSec τ x).1, (corrSec τ y).1) +
      (((corrLiftDiff hξ : L) : V), ((corrLiftDiff hη : L) : V)) = (ξ, η) :=
    Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  rw [corrFactor_eq, corrFactor_eq, h1, b.multiplier_add, h2, mul_assoc]

/-- The associativity constraint of the model is the trivial one in the trivialisations at
lifts `(ξ, η)`, `(ξ + η, ζ)`, `(η, ζ)` and `(ξ, η + ζ)`. -/
theorem corrMul_assoc (x y z : CorrespondenceSpace τ) (ξ η ζ : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x)
    (hη : (η : V ⧸ L.toAddSubgroup) = toTorus τ y)
    (hζ : (ζ : V ⧸ L.toAddSubgroup) = toTorus τ z)
    (hξη : ((ξ + η : V) : V ⧸ L.toAddSubgroup) = toTorus τ (x + y))
    (hηζ : ((η + ζ : V) : V ⧸ L.toAddSubgroup) = toTorus τ (y + z))
    (φ₁ : corrSky b (x + y) ⟶ corrSky b x ⊗ corrSky b y)
    (φ₂ : corrSky b (x + y + z) ⟶ corrSky b (x + y) ⊗ corrSky b z)
    (ψ₁ : corrSky b (y + z) ⟶ corrSky b y ⊗ corrSky b z)
    (ψ₂ : corrSky b (x + (y + z)) ⟶ corrSky b x ⊗ corrSky b (y + z))
    (H : (corrMul b x y ξ η hξ hη φ₁).1 0 * (corrMul b (x + y) z (ξ + η) ζ hξη hζ φ₂).1 0 =
      (corrMul b y z η ζ hη hζ ψ₁).1 0 * (corrMul b x (y + z) ξ (η + ζ) hξ hηζ ψ₂).1 0)
    (e : corrSky b (x + y + z) = corrSky b (x + (y + z))) :
    φ₂ ≫ (φ₁ ▷ corrSky b z) ≫ (α_ (corrSky b x) (corrSky b y) (corrSky b z)).hom =
      eqToHom e ≫ ψ₂ ≫ (corrSky b x ◁ ψ₁) := by
  simp only [corrMul_apply_zero] at H
  obtain ⟨π, hπ⟩ := corrDefect_mem (τ := τ) x y
  have hπ' : (π : V) = (corrSec τ x).1 + (corrSec τ y).1 - (corrSec τ (x + y)).1 :=
    congrArg Prod.fst hπ
  obtain ⟨n, hn⟩ := b.integral π π.2 _ (corrLiftDiff hζ).2
  have hF : corrFactor b hξ hη * corrFactor b hξη hζ =
      Complex.exp (Real.pi * Complex.I * ((corrAssocExp b x y z : ℝ) : ℂ)) *
        (corrFactor b hη hζ * corrFactor b hξ hηζ) := by
    simp only [corrFactor, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    refine Twisting.Refinement.exp_pi_eq_of_eq_add n ?_
    rw [hπ', show ((corrLiftDiff hζ : L) : V) = ζ - (corrSec τ z).1 from rfl] at hn
    rw [corrAssocExp_eq, ← hn]
    simp only [Twisting.Refinement.multExp, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply]
    ring
  have hne : corrFactor b hη hζ * corrFactor b hξ hηζ ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have hL : ∀ f : PUnit.{1} × PUnit.{1} → ℂ, ∑ j, f j = f (PUnit.unit, PUnit.unit) :=
    fun f => Fintype.sum_subsingleton f _
  have hR : ∀ f : PUnit.{1} → ℂ, ∑ j, f j = f PUnit.unit := fun f => Fintype.sum_subsingleton f _
  have hLL : ∀ f : (PUnit.{1} × PUnit.{1}) × PUnit.{1} → ℂ,
      ∑ j, f j = f ((PUnit.unit, PUnit.unit), PUnit.unit) := fun f => Fintype.sum_subsingleton f _
  rw [mat_comp_apply, mat_comp_apply]
  refine (hL _).trans (Eq.trans ?_ (hR _).symm)
  rw [mat_comp_apply, mat_comp_apply]
  refine (congrArg (fun t => _ * t) (hLL _)).trans
    (Eq.trans ?_ (congrArg (fun t => _ * t) (hL _)).symm)
  rw [mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, if_pos rfl, if_pos rfl, if_pos rfl,
    mat_eqToHom_corrSky b (add_assoc x y z) e, one_mul]
  change mat φ₂ PUnit.unit (PUnit.unit, PUnit.unit) *
      (mat φ₁ PUnit.unit (PUnit.unit, PUnit.unit) *
        Complex.exp (Real.pi * Complex.I * ((corrAssocExp b x y z : ℝ) : ℂ))) =
    mat ψ₂ PUnit.unit (PUnit.unit, PUnit.unit) * mat ψ₁ PUnit.unit (PUnit.unit, PUnit.unit)
  apply mul_left_cancel₀ hne
  linear_combination H - (mat φ₁ PUnit.unit (PUnit.unit, PUnit.unit) *
    mat φ₂ PUnit.unit (PUnit.unit, PUnit.unit)) * hF

/-- In the trivialisations at lifts `ξ`, `η` of points with the weights `μ`, `ν` the braiding of
the model is the scalar `exp (π i (2 ν(ξ) - ⟨ξ, η⟩))`. -/
theorem corrMul_braiding (μ ν : weightLattice L) (ξ η : V)
    (φ : corrSky b (QuotientAddGroup.mk (ξ, μ) + QuotientAddGroup.mk (η, ν)) ⟶
      corrSky b (QuotientAddGroup.mk (ξ, μ)) ⊗ corrSky b (QuotientAddGroup.mk (η, ν)))
    (e : corrSky b (QuotientAddGroup.mk (η, ν) + QuotientAddGroup.mk (ξ, μ)) =
      corrSky b (QuotientAddGroup.mk (ξ, μ) + QuotientAddGroup.mk (η, ν))) :
    (corrMul b (QuotientAddGroup.mk (η, ν)) (QuotientAddGroup.mk (ξ, μ)) η ξ rfl rfl
        (eqToHom e ≫ φ ≫ (β_ _ _).hom)).1 0 =
      Complex.exp (Real.pi * Complex.I *
          ((2 * (ν : Module.Dual ℝ V) ξ - τ.form ξ η : ℝ) : ℂ)) *
        (corrMul b (QuotientAddGroup.mk (ξ, μ)) (QuotientAddGroup.mk (η, ν)) ξ η rfl rfl φ).1 0 := by
  have hmem : ∀ p : V × weightLattice L,
      p - corrSec τ (QuotientAddGroup.mk p) ∈ diagonalLattice τ := fun p => by
    refine (QuotientAddGroup.eq_zero_iff _).1 ?_
    rw [QuotientAddGroup.mk_sub, corrSec, QuotientAddGroup.out_eq', sub_self]
  obtain ⟨π, hπ⟩ := hmem (ξ, μ)
  obtain ⟨π', hπ'⟩ := hmem (η, ν)
  have h1 : (π : V) = ξ - (corrSec τ (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ)).1 := congrArg Prod.fst hπ
  have h1' : (π' : V) = η - (corrSec τ (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ)).1 := congrArg Prod.fst hπ'
  have h2 : ∀ v, τ.form (π' : V) v =
      (ν : Module.Dual ℝ V) v - ((corrSec τ (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ)).2 : Module.Dual ℝ V) v :=
    fun v => congrArg (fun p : V × weightLattice L => (p.2 : Module.Dual ℝ V) v) hπ'
  have hm : mat (eqToHom e ≫ φ ≫ (β_ (corrSky b (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ)) (corrSky b (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ))).hom)
      PUnit.unit (PUnit.unit, PUnit.unit) =
      mat φ PUnit.unit (PUnit.unit, PUnit.unit) *
        Complex.exp (Real.pi * Complex.I * ((corrBraidExp b (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ) (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ) : ℝ) : ℂ)) := by
    rw [mat_comp_apply]
    refine (Fintype.sum_subsingleton _ PUnit.unit).trans ?_
    rw [mat_eqToHom_corrSky b (add_comm (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ) (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ)) e, one_mul, mat_comp_apply]
    refine (Fintype.sum_subsingleton _ (PUnit.unit, PUnit.unit)).trans ?_
    exact congrArg (fun t => _ * t) (mat_braiding_hom_swap (ζ := corrCocycle b) (corrSky b (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ))
      (corrSky b (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ)) PUnit.unit PUnit.unit)
  obtain ⟨m, hm'⟩ := b.integral π' π'.2 π π.2
  obtain ⟨k, hk⟩ := ν.2 π π.2
  refine (corrMul_apply_zero b (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ) (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ) η ξ rfl rfl _).trans
    (Eq.trans ?_ (congrArg (fun t => Complex.exp (Real.pi * Complex.I *
          ((2 * (ν : Module.Dual ℝ V) ξ - τ.form ξ η : ℝ) : ℂ)) * t)
      (corrMul_apply_zero b (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ) (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ) ξ η rfl rfl φ)).symm)
  rw [hm, mul_comm (mat φ _ _), ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [corrFactor, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  refine Twisting.Refinement.exp_pi_eq_of_eq_add (m - k) ?_
  push_cast
  rw [h1, h1'] at hm'
  rw [h1] at hk
  have h3 := h2 (corrSec τ (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ)).1
  rw [h1'] at h3
  have h4 := b.symmetrize ξ η
  have h5 := b.symmetrize (η - (corrSec τ (QuotientAddGroup.mk (η, ν) : CorrespondenceSpace τ)).1) (corrSec τ (QuotientAddGroup.mk (ξ, μ) : CorrespondenceSpace τ)).1
  simp only [corrBraidExp, corrExp, Twisting.Refinement.multExp, map_sub,
    LinearMap.sub_apply] at *
  linarith

/-- The correspondence skyscraper category of a twisting with a refinement: the vector spaces
graded by the correspondence space with finite support, with the associativity constraint and
the braiding of `corrCocycle`, trivialised at lifts by `corrMul`. -/
noncomputable def correspondenceModel : CorrespondenceSkyscraperCategory.{max 1 w, 0} b where
  toBraidedSkyscraperCategory :=
    BraidedSkyscraperCategory.ofAbelianCocycle (corrCocycle b) _ (corrCocycle_braid_self b)
  mul := corrMul b
  mul_translate x y ξ η g hξ hη hξ' hη' φ := corrMul_translate b x y ξ η g hξ hη hξ' hη' φ
  mul_assoc x y z ξ η ζ hξ hη hζ hξη hηζ φ₁ φ₂ ψ₁ ψ₂ H :=
    corrMul_assoc b x y z ξ η ζ hξ hη hζ hξη hηζ φ₁ φ₂ ψ₁ ψ₂ H _
  braiding_continuous μ ν :=
    ⟨fun p => Complex.exp (Real.pi * Complex.I *
        ((2 * (ν : Module.Dual ℝ V) p.1 - τ.form p.1 p.2 : ℝ) : ℂ)), by
      have : FiniteDimensional ℝ V := τ.isLattice.1
      have h1 : Continuous fun p : V × V => (ν : Module.Dual ℝ V) p.1 :=
        (LinearMap.continuous_of_finiteDimensional _).comp continuous_fst
      have h2 : Continuous fun p : V × V => τ.form p.1 p.2 :=
        ((LinearMap.toContinuousLinearMap
          (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ τ.form)).continuous₂ :)
      fun_prop,
      fun ξ η φ => corrMul_braiding b μ ν ξ η φ _⟩

end TwistedSkyscraper
