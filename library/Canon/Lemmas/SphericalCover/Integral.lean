import Canon.Lemmas.SphericalCover.Premodular
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.Integral

/-!
# The simple objects of the spherical cover of an integral braided fusion category

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero
in which the Frobenius–Perron dimensions of all objects are integers.  The classes of simple
objects of its spherical cover are the pairs of a class of simple objects of `C` and a sign;
the Frobenius–Perron dimension of the cover, read on the classes, is a multiplicative function
with positive integral values, the one of `C` on the underlying class; and the two classes
over one class of `C` have opposite dimensions for the twist of the spherical structure
(`TensorCat.SphericalCover.exists_equiv_simpleClass_prod_bool`).
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace SphericalCover

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C]

/-- **The classes of simple objects of the spherical cover of an integral braided fusion
category.** They are the pairs of a class of simple objects of `C` and a sign, through an
equivalence `e` with the following properties.  There is a function `F` with natural values on
the classes of the cover that gives the Frobenius–Perron dimension of the underlying class of
`C`; it is multiplicative for the fusion rule of the cover, is `1` at the class of the unit
object, vanishes nowhere and is invariant under duality.  The class of the unit object of the
cover lies over the class of the unit object of `C`, the two classes over one class of `C`
have opposite dimensions for the twist of the spherical structure of the cover, and the
underlying object of the representative of a class of the cover is isomorphic to the
representative of the class of `C` under it. -/
theorem exists_equiv_simpleClass_prod_bool [IsFusion k (SphericalCover C)]
    [Fintype (SimpleClass (SphericalCover C))] (hC : ∀ X : C, ∃ n : ℤ, FPdim X = n) :
    ∃ (e : SimpleClass (SphericalCover C) ≃ SimpleClass C × Bool)
      (F : SimpleClass (SphericalCover C) → ℕ),
      (∀ y, (F y : ℝ) = FPdim (e y).1.out) ∧
      (∀ x y, F x * F y = ∑ z, fusionCoeff k x.out y.out z.out * F z) ∧
      F (SimpleClass.unit k (SphericalCover C)) = 1 ∧ (∀ x, F x ≠ 0) ∧
      (∀ x, F (SimpleClass.dual k x) = F x) ∧
      (e (SimpleClass.unit k (SphericalCover C))).1 = SimpleClass.unit k C ∧
      (∀ a, ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (e.symm (a, false)).out =
        -ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) (e.symm (a, true)).out) ∧
      ∀ y, Nonempty ((forget C).obj y.out ≅ (e y).1.out) := by
  classical
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := exists_simple_signObj k h2 (C := C)
  let e₀ : SimpleClass C × Bool ≃ SimpleClass (SphericalCover C) :=
    @SimpleClass.equivOfComplete _ _ _ _ (signObj hN) hsimple (signObj_injective hN h2) hsurj
  have hiso : ∀ t, Nonempty ((e₀ t).out ≅ signObj hN t) := fun t =>
    @SimpleClass.nonempty_out_mk_iso _ _ _ (signObj hN t) (hsimple t)
  have hFP : ∀ A : SphericalCover C, FPdim A = FPdim A.obj := fun A => by
    let _ := IsLocallyFinite.toAbelian k C
    have := preservesFiniteLimits_of_isSemisimple k (forget C)
    have := preservesFiniteColimits_of_isSemisimple k (forget C)
    exact (FrobeniusPerron.FPdim_map_obj k k (forget C) A).symm
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ :=
    FrobeniusPerron.exists_natDim_of_forall_int k (C := SphericalCover C)
      (fun A => by rw [hFP]; exact hC _)
  have hdim : ∀ (a : SimpleClass C) (c : k) (hc : c * c = 1),
      PivotalCategoryB.scalarDim k (frameObj hN a c hc) = c⁻¹ * d a := fun a c hc => by
    have h1 : PivotalCategoryB.dim (frameObj hN a c hc)
        = (c⁻¹ * d a) • 𝟙 (𝟙_ (SphericalCover C)) := by
      refine hom_ext ?_
      rw [PivotalCategoryB.dim, leftTrace_hom]
      change @Pivotal.leftTrace C _ _ a.out (a.outᘁ) _
        (SquaredNorm.rescale c (left_ne_zero_of_mul_eq_one hc) (a.outᘁ) a.out) (𝟙 a.out) =
        (c⁻¹ * d a) • 𝟙 (𝟙_ C)
      rw [SquaredNorm.leftTrace_rescale, hN.leftTrace_id, smul_smul]
    have h0 : 𝟙 (𝟙_ (SphericalCover C)) ≠ 0 :=
      have := IsFusion.simple_unit k (SphericalCover C)
      id_nonzero _
    rw [PivotalCategoryB.scalarDim, h1, endScalar_smul_id k h0]
  refine ⟨e₀.symm, F, fun y => ?_, hF2, hF3, hF4, hF5, ?_, fun a => ?_, fun y => ?_⟩
  · obtain ⟨φ⟩ := hiso (e₀.symm y)
    rw [Equiv.apply_symm_apply] at φ
    rw [hF1, hFP]
    exact FrobeniusPerron.FPdim_eq_of_iso ((forget C).mapIso φ)
  · obtain ⟨φ⟩ := hiso (e₀.symm (SimpleClass.unit k (SphericalCover C)))
    rw [Equiv.apply_symm_apply] at φ
    obtain ⟨ψ⟩ := SimpleClass.nonempty_unit_out_iso k (C := SphericalCover C)
    obtain ⟨χ⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨(forget C).mapIso (φ.symm ≪≫ ψ) ≪≫ χ.symm⟩
  · obtain ⟨φ₁⟩ := hiso (a, false)
    obtain ⟨φ₂⟩ := hiso (a, true)
    rw [Equiv.symm_symm, ribbonScalarDim_eq_of_iso k _ φ₁, ribbonScalarDim_eq_of_iso k _ φ₂,
      ribbonScalarDim_pivotalTwist, ribbonScalarDim_pivotalTwist]
    change PivotalCategoryB.scalarDim k (frameObj hN a _ _) =
      -PivotalCategoryB.scalarDim k (frameObj hN a _ _)
    rw [hdim, hdim]
    simp
  · obtain ⟨φ⟩ := hiso (e₀.symm y)
    rw [Equiv.apply_symm_apply] at φ
    exact ⟨(forget C).mapIso φ⟩

end SphericalCover

end TensorCat
