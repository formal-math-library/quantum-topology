import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.VecG.Modular

/-!
# Graded vector spaces with a symmetric braiding and the trivial twist

Let `ζ = (ω, c)` be an abelian 3-cocycle on a finite abelian group `G` whose braiding is
symmetric: `c(g, h) c(h, g) = 1`.  Then the identity is a ribbon structure on
`TensorCat.VecG k ζ.toCocycle`, different from the twist `c(g, g)` when some `c(g, g)` is `-1`.
For it

* the category is pre-modular (`TensorCat.VecG.isPremodular_refl`);
* the twist of every simple object is `1` and the dimension of the simple object of degree `g`
  is the sign `c(g, g)⁻¹` (`TensorCat.VecG.ribbonScalarDim_refl_out`);
* the S-matrix has the entries `c(g, g)⁻¹ c(h, h)⁻¹`, the products of the dimensions
  (`TensorCat.VecG.sMatrix_refl`).

For the model of super vector spaces the odd line has dimension `-1`.
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- When `c(g, h) c(h, g) = 1`, the double braiding of two graded vector spaces is the
identity. -/
theorem double_braiding_eq_id (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1)
    (X Y : VecG k (toCocycle ζ)) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [double_braiding_eq]
  exact (mono_refl_eq_id_iff _ _).2 fun p => by rw [hsym]; rfl

/-- When the braiding is symmetric, the identity is a ribbon structure on graded vector
spaces. -/
theorem isRibbon_refl (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) :
    IsRibbon (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, double_braiding_eq_id ζ hsym]
  · simp

/-- When the braiding is symmetric, graded vector spaces of a finite abelian group with the
trivial twist form a pre-modular category. -/
theorem isPremodular_refl [Finite G] (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) :
    IsPremodular k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) :=
  ⟨(isPremodular_twist ζ).1, isRibbon_refl ζ hsym⟩

/-- The twist scalar of a simple object for the trivial twist is `1`. -/
theorem twistScalar_refl_out (g : G) :
    twistScalar k (Iso.refl (𝟭 (VecG k (toCocycle ζ))))
      (simpleClassEquiv k (toCocycle ζ) g).out = 1 :=
  endScalar_id k (id_nonzero (simpleClassEquiv k (toCocycle ζ) g).out)

/-- With the trivial twist, the dimension of the simple object of degree `g` is the scalar
`c(g, g)⁻¹`. -/
theorem ribbonScalarDim_refl_out (g : G) :
    ribbonScalarDim k (Iso.refl (𝟭 (VecG k (toCocycle ζ))))
      (simpleClassEquiv k (toCocycle ζ) g).out = (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  have h1 : ribbonDim (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) (single k (toCocycle ζ) g) =
      ribbonTrace (twist ζ) ((twist ζ).inv.app (single k (toCocycle ζ) g)) := by
    simp [ribbonDim, ribbonTrace]
  have h2 : (twist ζ).inv.app (single k (toCocycle ζ) g) =
      (((ζ.1.2 g g)⁻¹ : kˣ) : k) • 𝟙 (single k (toCocycle ζ) g) := by
    have h := (twist ζ).inv_hom_id_app (single k (toCocycle ζ) g)
    rw [twist_hom_app_single, Linear.comp_smul] at h
    simp only [Functor.id_obj, Category.comp_id] at h
    rw [← h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h3 : mat (𝟙 (single k (toCocycle ζ) g)) = 1 := mat_id _
  have h4 : Fintype.card (single k (toCocycle ζ) g).ι = 1 := Fintype.card_unique
  rw [ribbonScalarDim, ribbonDim_eq_of_iso _ e, h1, h2, ribbonTrace_twist, mat_smul, h3,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [Functor.id_obj]
  rw [h4, Nat.cast_one, smul_eq_mul, mul_one]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- When the braiding is symmetric, the S-matrix for the trivial twist has the entries
`c(g, g)⁻¹ c(h, h)⁻¹`, the products of the dimensions. -/
theorem sMatrix_refl [Finite G] (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) (g h : G) :
    sMatrix k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) (simpleClassEquiv k (toCocycle ζ) g)
      (simpleClassEquiv k (toCocycle ζ) h) =
        (((ζ.1.2 g g)⁻¹ : kˣ) : k) * (((ζ.1.2 h h)⁻¹ : kˣ) : k) := by
  have hF : IsFusion k (VecG k (toCocycle ζ)) := (isPremodular_twist ζ).1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := VecG k (toCocycle ζ))
  have := IsMultitensor.monoidalLinear (k := k) (C := VecG k (toCocycle ζ))
  have hU : Function.Bijective (algebraMap k (End (𝟙_ (VecG k (toCocycle ζ))))) :=
    IsTensor.unit_end
  change endScalar k (sPairing _ (simpleClassEquiv k (toCocycle ζ) g).out
    (simpleClassEquiv k (toCocycle ζ) h).out) = _
  rw [sPairing, double_braiding_eq_id ζ hsym, ← ribbonScalarDim_refl_out,
    ← ribbonScalarDim_refl_out, ← (isRibbon_refl ζ hsym).1.ribbonScalarDim_tensor k hU]
  rfl

end VecG

end TensorCat
