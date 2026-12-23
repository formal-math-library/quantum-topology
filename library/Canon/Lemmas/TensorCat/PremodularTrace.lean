import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Scalar traces over the simple classes of a braided fusion category

Let `C` be a braided fusion category over an algebraically closed field `k` with an
automorphism `θ` of the identity functor.  Traces and dimensions are taken with respect to `θ`
(`TensorCat.ribbonTrace`, `TensorCat.ribbonDim`, `TensorCat.sPairing`) and are read as elements
of `k` by `TensorCat.endScalar`.  The statements of this file are about these scalars for the
chosen representatives `TensorCat.SimpleClass.out` of the classes of simple objects; they are
the entries of the S-matrix and the dimensions of a pre-modular category, written out, so that
the file sits below the definitions of the S-matrix.

* `TensorCat.endScalar_ribbonTrace_app_eq_sum`: for an additive endofunctor `F` and a natural
  endomorphism `m` of `F`, the trace of `m_A` is the sum over the classes `w` of simple objects
  of `dim Hom(w, A)` times the trace of `m_w`.
* `TensorCat.endScalar_ribbonDim_eq_sum`, `TensorCat.endScalar_sPairing_eq_sum`: the dimension
  and the traces `s_{V,A}` of the double braiding are additive in `A` in this sense.
* `TensorCat.endScalar_sPairing_mul_endScalar_sPairing`: for a twist `θ`,
  `s_{X,Y} s_{X,Z} = d(X) ∑_W N_{YZ}^W s_{X,W}` (EGNO Proposition 8.13.10).
* `TensorCat.endScalar_ribbonDim_ne_zero`: the dimension of a simple object is not zero.
* `TensorCat.endScalar_sPairing_out_unit_out`: `s_{X,𝟙} = d(X)`.
* `TensorCat.endScalar_ribbonDim_unit_out`: for a twist, the unit class has dimension `1`.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

section Sum

variable [Fintype (SimpleClass C)]

/-- **Additivity of traces of natural endomorphisms.** In a braided fusion category over an
algebraically closed field, let `m` be a natural endomorphism of an additive endofunctor `F`.
Then the trace of `m_A` is the sum, over the classes `w` of simple objects, of the multiplicity
`dim Hom(w, A)` times the trace of `m_w`. -/
theorem endScalar_ribbonTrace_app_eq_sum (F : C ⥤ C) [F.Additive] (m : F ⟶ F) (A : C) :
    endScalar k (ribbonTrace θ (m.app A)) =
      ∑ w : SimpleClass C,
        (finrank k (w.out ⟶ A) : k) * endScalar k (ribbonTrace θ (m.app w.out)) := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h := cyclic_id_eq_sum_simpleClass k
    (fun (A : C) (f : A ⟶ A) => endScalar k (ribbonTrace θ (m.app A ≫ F.map f)))
    (fun A => by rw [F.map_zero, comp_zero, ribbonTrace_zero, endScalar_zero])
    (fun A f g => by rw [F.map_add, Preadditive.comp_add, ribbonTrace_add, endScalar_add hU])
    (fun A B f g => by
      rw [F.map_comp, ← Category.assoc, ribbonTrace_comm, ← Category.assoc, m.naturality g,
        Category.assoc, ← F.map_comp])
    A
  simp only [F.map_id, Category.comp_id, nsmul_eq_mul] at h
  exact h

/-- The dimension, as a scalar, is additive: `d(A) = ∑_w dim Hom(w, A) d(w)`, the sum over the
classes of simple objects. -/
theorem endScalar_ribbonDim_eq_sum (A : C) :
    endScalar k (ribbonDim θ A) =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * endScalar k (ribbonDim θ w.out) := by
  have h := endScalar_ribbonTrace_app_eq_sum k θ (𝟭 C) (𝟙 (𝟭 C)) A
  simpa [ribbonDim] using h

/-- The traces of the double braiding are additive in the second object:
`s_{V,A} = ∑_w dim Hom(w, A) s_{V,w}`, the sum over the classes of simple objects. -/
theorem endScalar_sPairing_eq_sum (V A : C) :
    endScalar k (sPairing θ V A) =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * endScalar k (sPairing θ V w.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact endScalar_ribbonTrace_app_eq_sum k θ (tensorLeft V)
    { app := fun A => (β_ V A).hom ≫ (β_ A V).hom
      naturality := fun A B f => by simp } A

/-- **The traces of the double braiding with a simple object are a character of the fusion
rules** (EGNO Proposition 8.13.10, formula (8.49)): in a braided fusion category over an
algebraically closed field with a twist `θ`, `s_{X,Y} s_{X,Z} = d(X) ∑_W N_{YZ}^W s_{X,W}` for
classes `X`, `Y`, `Z` of simple objects, where `s_{X,Y}` is the scalar of the trace of the
double braiding of the representatives and `d(X)` the scalar of the dimension. -/
theorem endScalar_sPairing_mul_endScalar_sPairing (hθ : IsTwist θ) (x y z : SimpleClass C) :
    endScalar k (sPairing θ x.out y.out) * endScalar k (sPairing θ x.out z.out) =
      endScalar k (ribbonDim θ x.out) *
        ∑ w : SimpleClass C,
          (fusionCoeff k y.out z.out w.out : k) * endScalar k (sPairing θ x.out w.out) := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hV : ∀ f : x.out ⟶ x.out, ∃ c : k, f = c • 𝟙 x.out := fun f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k x.out) f).imp fun _ h => h.symm
  have h1 := congrArg (endScalar k)
    (sPairing_tensor_comp_ribbonDim (k := k) hθ x.out hV y.out z.out)
  rw [endScalar_comp hU, endScalar_comp hU, endScalar_sPairing_eq_sum k θ x.out] at h1
  rw [mul_comm (endScalar k (ribbonDim θ x.out))]
  exact h1.symm

end Sum

/-- **Dimensions of simple objects do not vanish**: in a braided fusion category over an
algebraically closed field, the dimension with respect to any automorphism `θ` of the identity
functor of a simple object is not the zero scalar. -/
theorem endScalar_ribbonDim_ne_zero (X : C) [Simple X] : endScalar k (ribbonDim θ X) ≠ 0 := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsLocallyFinite.hasKernels k C
  have := IsFusion.simple_unit k C
  intro h
  have h0 : ribbonDim θ X = 0 := (endScalar_eq_zero_iff hU _).mp h
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation] at h0
  obtain ⟨n, S, _, _, ⟨e⟩⟩ :=
    IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k (X ⊗ (Xᘁ : C)))
  refine Semisimple.coevaluation_comp_ne_zero k X (Xᘁ : C) e ?_ h0
  intro h1
  have h2 : ((𝟙 X ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ ε_ X (Xᘁ : C) =
      ((𝟙 X ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ 0 := by
    rw [Category.assoc, h1, comp_zero]
  exact Semisimple.evaluation_ne_zero X (Xᘁ : C) (id_nonzero X) ((cancel_epi _).mp h2)

section Labels

omit [IsAlgClosed k] in
/-- The trace of the double braiding of the representative of a class with the representative
of the unit class is the dimension: `s_{X,𝟙} = d(X)`. -/
theorem endScalar_sPairing_out_unit_out (x : SimpleClass C) :
    endScalar k (sPairing θ x.out (SimpleClass.unit k C).out) =
      endScalar k (ribbonDim θ x.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  rw [sPairing_congr θ (Iso.refl x.out) e, sPairing_unit_right]

/-- For a twist `θ` on a braided fusion category over an algebraically closed field, the
representative of the unit class has dimension `1`. -/
theorem endScalar_ribbonDim_unit_out (hθ : IsTwist θ) :
    endScalar k (ribbonDim θ (SimpleClass.unit k C).out) = 1 := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have h1 : ribbonDim θ ((SimpleClass.unit k C).out ⊗ (SimpleClass.unit k C).out) =
      ribbonDim θ (SimpleClass.unit k C).out :=
    ribbonDim_eq_of_iso θ ((e ⊗ᵢ e) ≪≫ λ_ (𝟙_ C) ≪≫ e.symm)
  rw [ribbonDim_tensor hθ] at h1
  have h2 := congrArg (endScalar k) h1
  rw [endScalar_comp hU] at h2
  exact mul_left_cancel₀ (endScalar_ribbonDim_ne_zero k θ (SimpleClass.unit k C).out)
    (h2.trans (mul_one _).symm)

end Labels

end TensorCat
