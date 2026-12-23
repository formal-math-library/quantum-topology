/-
Graded vector spaces with the braiding of an abelian 3-cocycle: the numbers `s̃`.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The numbers `s̃` of graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle `(ω, c)` with values in the units of an
algebraically closed field `k`, the category `Vec_G` of `G`-graded vector spaces, with the
associator of `ω` and the braiding of `c`, is a braided fusion category.  Its simple objects are
the one-dimensional objects of the degrees `g ∈ G`.

* `TensorCat.VecG.monodromy_single`: the double braiding of the one-dimensional objects of
  degrees `g` and `h` is the scalar `c(g,h) c(h,g)`.
* `TensorCat.VecG.sTildeOf_eq`: for simple objects `X` and `Y` of degrees `g` and `h`, and for
  any isomorphisms of `X` and `Y` with their double duals, `s̃_{X,Y} = c(g,h) c(h,g)`.
* `TensorCat.VecG.semionCyclic`, `TensorCat.VecG.semionCyclic_braid`: the cyclic abelian
  3-cocycle of the fourth root of unity `i` on the group of order two, with braiding scalar `i`
  of the generator with itself.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The double braiding of the one-dimensional objects of degrees `g` and `h` is the scalar
`c(g,h) c(h,g)`. -/
theorem monodromy_single (g h : G) :
    Pivotal.monodromy (single k (mulAbelianCocycles₃.toCocycle ζ) g)
        (single k (mulAbelianCocycles₃.toCocycle ζ) h) =
      ((ζ.1.2 g h : k) * (ζ.1.2 h g : k)) •
        𝟙 (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
          single k (mulAbelianCocycles₃.toCocycle ζ) h) := by
  unfold Pivotal.monodromy
  rw [double_braiding_eq]
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_mono_apply, mat_smul_apply, mat_id_apply, if_pos rfl, mul_one, ← Units.val_mul]
  exact if_pos rfl

variable [IsAlgClosed k] [Finite G]

/-- Over an algebraically closed field every endomorphism of a simple graded vector space is a
scalar. -/
theorem exists_eq_smul_id_of_simple (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (hX : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  let := IsLocallyFinite.toAbelian k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have := IsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

/-- **The numbers `s̃` of graded vector spaces.** Let `X` and `Y` be simple objects of degrees
`g` and `h`, that is, isomorphic to the one-dimensional objects of these degrees. For any
isomorphisms of `X` and `Y` with their double duals, `s̃_{X,Y} = c(g,h) c(h,g)`. -/
theorem sTildeOf_eq {X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)} [Simple X] [Simple Y]
    {g h : G} (eX : X ≅ single k (mulAbelianCocycles₃.toCocycle ζ) g)
    (eY : Y ≅ single k (mulAbelianCocycles₃.toCocycle ζ) h)
    (ψX : X ≅ ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ))
    (ψY : Y ≅ ((Yᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ)) :
    sTildeOf k ψX ψY = (ζ.1.2 g h : k) * (ζ.1.2 h g : k) := by
  let Y₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ) :=
    single k (mulAbelianCocycles₃.toCocycle ζ) h
  let _ : ExactPairing (Y₂ᘁ) Y₂ := inferInstanceAs (ExactPairing (ᘁY₂) Y₂)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (unit_end (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).2
    (Pivotal.rightTrace Y₂ (Y₂ᘁ) (𝟙 Y₂))
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k (exists_eq_smul_id_of_simple ζ) Y₂ (Y₂ᘁ) hd
  have hm := Pivotal.encircle_eq_smul_of_iso Y₂ (Y₂ᘁ) eX.symm
    (Pivotal.encircle_eq_smul_of_monodromy_eq_smul Y₂ (Y₂ᘁ) (monodromy_single ζ g h) hd)
  rw [sTildeOf_eq_div_of_simple k (exists_eq_smul_id_of_simple ζ) ψX ψY eY hm hd,
    mul_div_cancel_right₀ _ hd0]

end VecG

namespace VecG

/-- The fourth root of unity `i`, as a unit of the complex numbers. -/
noncomputable def semionUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- The fourth power of the unit `i` of the complex numbers is `1`. -/
theorem semionUnit_pow : semionUnit ^ (2 * 2) = 1 := by
  apply Units.ext
  simp [semionUnit]

/-- The semion cocycle: the cyclic abelian 3-cocycle of the fourth root of unity `i` on the
group of order two. Its braiding scalar of the generator with itself is `i`, and its associator
is not trivial. -/
noncomputable def semionCyclic : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  mulAbelianCocycles₃.cyclic (n := 2) semionUnit semionUnit_pow semionUnit_pow

/-- The braiding scalars of the semion cocycle are `c(a, b) = i ^ (a b)`. -/
theorem semionCyclic_braid (a b : Multiplicative (ZMod 2)) :
    ((semionCyclic.1.2 a b : ℂˣ) : ℂ) = Complex.I ^ (a.toAdd.val * b.toAdd.val) := by
  change ((cyclicBraid semionUnit a b : ℂˣ) : ℂ) = _
  rw [cyclicBraid, Units.val_pow_eq_pow_val]
  rfl

/-- The double braiding scalar of the generator of the group of order two with itself is `-1`
for the semion cocycle. -/
theorem semionCyclic_braid_generator :
    ((semionCyclic.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) *
      ((semionCyclic.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = -1 := by
  rw [semionCyclic_braid]
  simp [ZMod.val_one]

/-- The braiding scalars of the semion cocycle with the identity element are `1`. -/
theorem semionCyclic_braid_one (a : Multiplicative (ZMod 2)) :
    ((semionCyclic.1.2 a 1 : ℂˣ) : ℂ) = 1 ∧ ((semionCyclic.1.2 1 a : ℂˣ) : ℂ) = 1 := by
  rw [semionCyclic_braid, semionCyclic_braid]
  simp

end VecG

end TensorCat
