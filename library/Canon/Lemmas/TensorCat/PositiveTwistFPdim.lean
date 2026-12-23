import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.Premodular

/-!
# The dimensions of a positive twist are the Frobenius–Perron dimensions

For a ribbon structure `θ` of a pre-modular category over an algebraically closed field `k` that
is positive for a homomorphism `φ : k →+* ℂ`, the image under `φ` of the dimension of a simple
object is its Frobenius–Perron dimension: formula (10) of Drinfeld–Gelaki–Nikshych–Ostrik.  The
dimensions are multiplicative for the fusion rules, so their images are the values of a
homomorphism of rings from the Grothendieck ring to the real numbers which is positive on the
classes of the simple objects, and the Frobenius–Perron dimension is the only such
homomorphism.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure that is positive for a homomorphism `φ` from the field to `ℂ`, the
image under `φ` of the dimension of a simple object is its Frobenius–Perron dimension. -/
theorem IsPositiveTwist.map_ribbonScalarDim_eq_FPdim {φ : k →+* ℂ} (h : IsPositiveTwist φ θ)
    (a : SimpleClass C) : φ (ribbonScalarDim k θ a.out) = ((FPdim a.out : ℝ) : ℂ) := by
  classical
  have := h.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hθ := h.1.2.1
  choose r hr hd using h.2
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hone : b (SimpleClass.unit k C) = 1 := by
    rw [hb, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
  have hN : ∀ i j, b i * b j = ∑ l, (fusionCoeff k i.out j.out l.out : ℤ) • b l := by
    intro i j
    simp only [hb]
    exact GrothendieckRing.mk_out_mul_mk_out k i j
  have h1 : r (SimpleClass.unit k C) = 1 := by
    apply Complex.ofReal_injective
    rw [← hd, ribbonScalarDim_unit_out k θ hθ, map_one, Complex.ofReal_one]
  have h2 : ∀ x y, r x * r y = ∑ z, (fusionCoeff k x.out y.out z.out : ℝ) * r z := by
    intro x y
    apply Complex.ofReal_injective
    have key := congrArg φ (ModularData.dim_mul_dim_eq_sum (sMatrix_mul_sMatrix k θ hθ)
      (sMatrix_symm k θ) (sMatrix_unit_right k θ) (ribbonScalarDim_unit_out k θ hθ) x y)
    rw [map_mul, map_sum, hd, hd] at key
    rw [Complex.ofReal_mul, key, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ => by
      rw [map_mul, map_natCast, hd, Complex.ofReal_mul, Complex.ofReal_natCast]
  let g : GrothendieckRing C →ₗ[ℤ] ℝ := b.constr ℤ r
  have hg : ∀ i, g (b i) = r i := fun i => b.constr_basis ℤ r i
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    have : (LinearMap.mul ℤ (GrothendieckRing C)).compr₂ g = (LinearMap.mul ℤ ℝ).compl₁₂ g g := by
      refine LinearMap.ext_basis b b fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, hg]
      rw [hN, map_sum, h2]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_zsmul, hg, zsmul_eq_mul]; norm_cast
    intro x y
    exact congrArg (fun F => F x y) this
  let f : GrothendieckRing C →+* ℝ :=
    { toFun := g, map_one' := by rw [← hone, hg, h1], map_mul' := hmul,
      map_zero' := map_zero g, map_add' := map_add g }
  have hf : ∀ i, f (GrothendieckRing.mk i.out) = r i := fun i => by
    rw [← hb]; exact hg i
  have hpos : ∀ X : C, Simple X → 0 ≤ f (GrothendieckRing.mk X) := by
    intro X hX
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← GrothendieckRing.mk_eq_of_iso e, hf]
    exact (hr _).le
  rw [hd a, FrobeniusPerron.FPdim_eq_of_ringHom_nonneg k f hpos a.out, hf]

end TensorCat
