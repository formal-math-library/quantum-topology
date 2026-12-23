/-
The ribbon structure of graded vector spaces with the braiding of an abelian 3-cocycle.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The ribbon structure of `Vec_G^(ω,c)`

For an abelian 3-cocycle `ζ = (ω, c)` on an abelian group `G` with values in the units of a
commutative ring `k`, the braided category `TensorCat.VecG k ζ.toCocycle` carries the twist
`TensorCat.VecG.twist ζ` that multiplies a basis vector of degree `g` by `c g g`.  This file
proves that it is a ribbon structure and computes its trace: the trace of an endomorphism is the
trace of its matrix, the dimension of an object is the number of its basis vectors, and the
trace of the double braiding of `δ_g` and `δ_h` is `c g h * c h g`.  Over a field, with the
classes of simple objects identified with the elements of `G` by
`TensorCat.VecG.simpleClassEquiv`, the matrix of these traces is non-degenerate exactly when
the scalars `c g h * c h g` have trivial radical.

A character `χ` of `G` gives the automorphism `TensorCat.VecG.charAut ω χ` of the identity
functor that multiplies a basis vector of degree `g` by `χ g`.  When the values of `χ` have
square `1`, the twist multiplied by it is another ribbon structure, for which the
one-dimensional object `δ_g` has dimension `χ g`.

Nothing here uses the S-matrix or modularity; those are in
`Canon.Lemmas.TensorCat.VecG.Modular`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A morphism between right duals that has the defining property of the mate is the mate. -/
theorem rightAdjointMate_eq_of_whiskerRight_comp_evaluation {C : Type*} [Category C]
    [MonoidalCategory C] {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y)
    (g : (Yᘁ : C) ⟶ (Xᘁ : C))
    (h : g ▷ X ≫ ε_ X (Xᘁ : C) = (Yᘁ : C) ◁ f ≫ ε_ Y (Yᘁ : C)) : fᘁ = g := by
  have h' := congrArg (tensorRightHomEquiv (Yᘁ : C) X (Xᘁ : C) (𝟙_ C)) h
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerLeft_comp_evaluation] at h'
  exact ((cancel_mono (λ_ _).inv).mp h').symm

end CategoryTheory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Twist

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist of an object: a basis vector of degree `g` is multiplied by `c g g`. -/
def twistIso (X : VecG k (toCocycle ζ)) : X ≅ X :=
  monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => ζ.1.2 (X.deg i) (X.deg i))

theorem twistIso_naturality {X Y : VecG k (toCocycle ζ)} (f : X ⟶ Y) :
    f ≫ (twistIso ζ Y).hom = (twistIso ζ X).hom ≫ f := by
  apply hom_ext
  intro i j
  simp only [twistIso, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · simp [mat_eq_zero f h]

/-- The twist of `Vec_G^(ω,c)`: the natural automorphism of the identity functor whose
component at an object is the diagonal matrix of the scalars `c g g`, `g` the degree of the
basis vector. -/
def twist : 𝟭 (VecG k (toCocycle ζ)) ≅
    𝟭 (VecG k (toCocycle ζ)) :=
  NatIso.ofComponents (twistIso ζ) (fun f => twistIso_naturality ζ f)

theorem twist_hom_app (X : VecG k (toCocycle ζ)) :
    (twist ζ).hom.app X = mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
      (fun i => (ζ.1.2 (X.deg i) (X.deg i) : k)) := rfl

theorem mat_twist_hom_app (X : VecG k (toCocycle ζ)) (i j : X.ι) :
    mat ((twist ζ).hom.app X) i j = if i = j then (ζ.1.2 (X.deg i) (X.deg i) : k) else 0 := rfl

/-- The twist is a balancing: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem isTwist_twist : IsTwist (twist ζ) := by
  intro X Y
  rw [twist_hom_app, twist_hom_app, twist_hom_app, braiding_hom_eq, braiding_hom_eq,
    tensorHom_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y⟩
  have h := congrArg Units.val (ζ.2.quad_mul (X.deg x) (Y.deg y))
  simp only [Units.val_mul] at h
  change (ζ.1.2 (X.deg x * Y.deg y) (X.deg x * Y.deg y) : k) =
    (ζ.1.2 (X.deg x) (Y.deg y) : k) * ((ζ.1.2 (Y.deg y) (X.deg x) : k) *
      ((ζ.1.2 (X.deg x) (X.deg x) : k) * (ζ.1.2 (Y.deg y) (Y.deg y) : k)))
  linear_combination h

end Twist

section Ribbon

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist is a ribbon structure: the dual of `θ_X` is `θ_{X^*}`, because
`c g⁻¹ g⁻¹ = c g g`. -/
theorem isRibbon_twist : IsRibbon (twist ζ) := by
  refine ⟨isTwist_twist ζ, fun X => ?_⟩
  refine rightAdjointMate_eq_of_whiskerRight_comp_evaluation _ _ ?_
  rw [twist_hom_app, twist_hom_app, mono_whiskerRight, whiskerLeft_mono]
  apply hom_ext
  rintro ⟨i, j⟩ ⟨⟩
  rw [mat_mono_comp, mat_mono_comp]
  by_cases hij : i = j
  · subst hij
    have h := congrArg Units.val (ζ.2.quad_inv (X.deg i))
    exact congrArg (· * _) h
  · have h0 : mat (ε_ X (Xᘁ : VecG k (toCocycle ζ))) (i, j) PUnit.unit = 0 := by
      rw [mat_rightEv]
      exact if_neg hij
    change _ * mat (ε_ X (Xᘁ : VecG k (toCocycle ζ))) (i, j) PUnit.unit =
      _ * mat (ε_ X (Xᘁ : VecG k (toCocycle ζ))) (i, j) PUnit.unit
    rw [h0, mul_zero, mul_zero]

theorem mat_braiding_comp_ev (X : VecG k (toCocycle ζ)) (p : X.ι × X.ι)
    (u : PUnit) :
    mat ((β_ X (Xᘁ : VecG k (toCocycle ζ))).hom ≫
        ε_ X (Xᘁ : VecG k (toCocycle ζ))) p u =
      if p.2 = p.1 then
        (ζ.1.2 (X.deg p.1) (X.deg p.2)⁻¹ : k) *
          (evScalar (toCocycle ζ) (X.deg p.2) : k)
      else 0 := by
  rw [braiding_hom_eq, mat_mono_comp, mat_rightEv]
  simp only [mul_ite, mul_zero]
  rfl

/-- The twist scalar, the braiding scalar of `δ_g ⊗ δ_g⁻¹` and the evaluation scalar multiply
to `1`: the one-dimensional objects have dimension `1`. -/
theorem quad_mul_braid_mul_evScalar (g : G) :
    (ζ.1.2 g g : k) * ((ζ.1.2 g g⁻¹ : k) *
      (evScalar (toCocycle ζ) g : k)) = 1 := by
  rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ζ.2.quad_mul_braid_inv]
  have h : ζ.1.1 g g⁻¹ g * (ζ.1.1 g 1 1 * ζ.1.1 1 1 g) *
      ((ζ.1.1 g g⁻¹ g)⁻¹ * ((ζ.1.1 1 1 g)⁻¹ * (ζ.1.1 g 1 1)⁻¹)) = 1 := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel1
  exact (congrArg Units.val h).trans Units.val_one

theorem mat_whiskerRight_comp_braiding_comp_ev {X : VecG k (toCocycle ζ)}
    (h : X ⟶ X) (p : X.ι × X.ι) (v : PUnit) :
    mat (h ▷ (Xᘁ : VecG k (toCocycle ζ)) ≫
        (β_ X (Xᘁ : VecG k (toCocycle ζ))).hom ≫
        ε_ X (Xᘁ : VecG k (toCocycle ζ))) p v =
      mat h p.1 p.2 * ((ζ.1.2 (X.deg p.2) (X.deg p.2)⁻¹ : k) *
        (evScalar (toCocycle ζ) (X.deg p.2) : k)) := by
  rw [mat_comp_apply]
  change ∑ q : X.ι × X.ι, _ = _
  rw [Finset.sum_eq_single (p.2, p.2)]
  · rw [mat_whiskerRight, if_pos rfl, mat_braiding_comp_ev, if_pos rfl]
  · intro q _ hq
    rw [mat_whiskerRight, mat_braiding_comp_ev]
    by_cases h2 : p.2 = q.2
    · by_cases h3 : q.2 = q.1
      · exact absurd (show q = (p.2, p.2) from Prod.ext (h3.symm.trans h2.symm) h2.symm) hq
      · rw [if_neg h3, mul_zero]
    · rw [if_neg h2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The trace with respect to the twist is the trace of the matrix. -/
theorem mat_ribbonTrace_twist {X : VecG k (toCocycle ζ)} (f : X ⟶ X)
    (u v : PUnit) :
    mat (X := 𝟙_ (VecG k (toCocycle ζ)))
      (Y := 𝟙_ (VecG k (toCocycle ζ))) (ribbonTrace (twist ζ) f) u v =
      (mat f).trace := by
  rw [ribbonTrace_eq_braiding_comp_evaluation, mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (η_ X (Xᘁ : VecG k (toCocycle ζ))) u p *
        mat ((f ≫ (twist ζ).hom.app X) ▷ (Xᘁ : VecG k (toCocycle ζ)) ≫
          (β_ X (Xᘁ : VecG k (toCocycle ζ))).hom ≫
          ε_ X (Xᘁ : VecG k (toCocycle ζ))) p v =
      if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_rightCoev, mat_whiskerRight_comp_braiding_comp_ev]
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, if_pos hp, one_mul, twist_hom_app, mat_comp_mono]
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      rw [mul_assoc, quad_mul_braid_mul_evScalar, mul_one, hp]
    · rw [if_neg hp, if_neg hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The trace with respect to the twist is the trace of the matrix, as a multiple of the
identity of the unit object. -/
theorem ribbonTrace_twist {X : VecG k (toCocycle ζ)} (f : X ⟶ X) :
    ribbonTrace (twist ζ) f =
      (mat f).trace • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  refine hom_ext (X := 𝟙_ (VecG k (toCocycle ζ)))
    (Y := 𝟙_ (VecG k (toCocycle ζ))) ?_
  rintro ⟨⟩ ⟨⟩
  rw [mat_ribbonTrace_twist, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

/-- The dimension of an object is the number of its basis vectors. -/
theorem ribbonDim_twist (X : VecG k (toCocycle ζ)) :
    ribbonDim (twist ζ) X =
      (Fintype.card X.ι : k) • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [ribbonDim, ribbonTrace_twist, mat_id, Matrix.trace_one]

/-- The trace of the double braiding of two objects is the sum of the scalars
`c g h * c h g` over the pairs of basis vectors, of degrees `g` and `h`. -/
theorem sPairing_twist (X Y : VecG k (toCocycle ζ)) :
    sPairing (twist ζ) X Y =
      (∑ i : X.ι, ∑ j : Y.ι,
        (ζ.1.2 (X.deg i) (Y.deg j) : k) * (ζ.1.2 (Y.deg j) (X.deg i) : k)) •
        𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [sPairing, ribbonTrace_twist, double_braiding_eq, Matrix.trace]
  congr 1
  change ∑ p : X.ι × Y.ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact if_pos rfl

end Ribbon

section Scalars

theorem id_unit_ne_zero {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    𝟙 (𝟙_ (VecG k ω)) ≠ 0 :=
  id_single_ne_zero (ω := ω) 1

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

theorem twist_hom_app_single (g : G) :
    (twist ζ).hom.app (single k (toCocycle ζ) g) =
      (ζ.1.2 g g : k) • 𝟙 (single k (toCocycle ζ) g) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_smul_id_single, mat_twist_hom_app, if_pos rfl]

/-- The twist of the one-dimensional object `δ_g` is the scalar `c g g`. -/
theorem endScalar_twist_single (g : G) :
    endScalar k ((twist ζ).hom.app (single k (toCocycle ζ) g)) =
      ζ.1.2 g g := by
  rw [twist_hom_app_single]
  exact endScalar_smul_id k (id_single_ne_zero g) _

/-- The twist of the chosen simple object of the class of `g` is the scalar `c g g`. -/
theorem endScalar_twist_out (g : G) :
    endScalar k ((twist ζ).hom.app (simpleClassEquiv k (toCocycle ζ) g).out) =
      ζ.1.2 g g := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  rw [endScalar_app_eq_of_iso k (twist ζ).hom e, endScalar_twist_single]

/-- The dimension of the one-dimensional object `δ_g` is `1`. -/
theorem endScalar_ribbonDim_twist_single (g : G) :
    endScalar k (ribbonDim (twist ζ) (single k (toCocycle ζ) g)) = 1 := by
  rw [ribbonDim_twist]
  have h : (Fintype.card (single k (toCocycle ζ) g).ι : k) = 1 := by
    rw [show Fintype.card (single k (toCocycle ζ) g).ι = 1 from
      Fintype.card_unique, Nat.cast_one]
  rw [h]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- The dimension of the chosen simple object of the class of `g` is `1`. -/
theorem endScalar_ribbonDim_twist_out (g : G) :
    endScalar k (ribbonDim (twist ζ) (simpleClassEquiv k (toCocycle ζ) g).out) =
      1 := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  rw [ribbonDim_eq_of_iso (twist ζ) e]
  exact endScalar_ribbonDim_twist_single ζ g

/-- The trace of the double braiding of `δ_g` and `δ_h` is `c g h * c h g`. -/
theorem sPairing_twist_single (g h : G) :
    sPairing (twist ζ) (single k (toCocycle ζ) g)
        (single k (toCocycle ζ) h) =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) •
        𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [sPairing_twist]
  congr 1
  change ∑ _i : PUnit, ∑ _j : PUnit, (ζ.1.2 g h : k) * (ζ.1.2 h g : k) = _
  simp

/-- The trace of the double braiding of the chosen simple objects of the classes of `g` and
`h` is the scalar `c g h * c h g`. -/
theorem endScalar_sPairing_twist_out (g h : G) :
    endScalar k (sPairing (twist ζ) (simpleClassEquiv k (toCocycle ζ) g).out
      (simpleClassEquiv k (toCocycle ζ) h).out) =
      ζ.1.2 g h * ζ.1.2 h g := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  obtain ⟨e'⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) h
  rw [sPairing_congr (twist ζ) e e', sPairing_twist_single]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- The trace of the double braiding of the dual of the chosen simple object of the class of
`g` with the chosen simple object of the class of `h` is the scalar `c g⁻¹ h * c h g⁻¹`. -/
theorem endScalar_sPairing_twist_rightDual_out (g h : G) :
    endScalar k (sPairing (twist ζ)
      ((simpleClassEquiv k (toCocycle ζ) g).out)ᘁ
      (simpleClassEquiv k (toCocycle ζ) h).out) =
      ζ.1.2 g⁻¹ h * ζ.1.2 h g⁻¹ := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  obtain ⟨e'⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) h
  let p : ExactPairing (simpleClassEquiv k (toCocycle ζ) g).out
      (single k (toCocycle ζ) g)ᘁ := exactPairingCongrLeft e
  have e₂ : ((simpleClassEquiv k (toCocycle ζ) g).out)ᘁ ≅
      single k (toCocycle ζ) g⁻¹ := rightDualIso inferInstance p
  rw [sPairing_congr (twist ζ) e₂ e', sPairing_twist_single]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- The matrix of the traces of the double braidings of the chosen simple objects is
non-degenerate exactly when no element of the group other than `1` has trivial double braiding
scalar `c g h * c h g` with every element `h`. -/
theorem nondegenerate_endScalar_sPairing_twist_iff [Finite G] :
    (Matrix.of fun a b : SimpleClass (VecG k (toCocycle ζ)) =>
      endScalar k (sPairing (twist ζ) a.out b.out)).Nondegenerate ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite G
  have : Fintype (SimpleClass (VecG k (toCocycle ζ))) :=
    Fintype.ofEquiv G (simpleClassEquiv k (toCocycle ζ))
  have hS : (Matrix.of fun a b : SimpleClass (VecG k (toCocycle ζ)) =>
      endScalar k (sPairing (twist ζ) a.out b.out)) =
      (PairingMatrix.matrix (k := k) fun g h : G => ζ.1.2 g h * ζ.1.2 h g).submatrix
        (simpleClassEquiv k (toCocycle ζ)).symm
        (simpleClassEquiv k (toCocycle ζ)).symm := by
    ext a b
    obtain ⟨g, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective a
    obtain ⟨h, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective b
    rw [Matrix.of_apply, endScalar_sPairing_twist_out, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, PairingMatrix.matrix_apply, Units.val_mul]
  rw [Matrix.nondegenerate_iff_det_ne_zero, hS, Matrix.det_submatrix_equiv_self]
  exact PairingMatrix.det_matrix_ne_zero_iff _ ζ.2.pairing_mul_left ζ.2.pairing_mul_right

end Scalars

section Character

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The automorphism of an object given by a character: a basis vector of degree `g` is
multiplied by `χ g`. -/
def charIso (X : VecG k ω) : X ≅ X :=
  monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => χ (X.deg i))

theorem charIso_naturality {X Y : VecG k ω} (f : X ⟶ Y) :
    f ≫ (charIso ω χ Y).hom = (charIso ω χ X).hom ≫ f := by
  apply hom_ext
  intro i j
  simp only [charIso, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · simp [mat_eq_zero f h]

/-- The automorphism of the identity functor of `Vec_G^ω` given by a character `χ` of `G`: its
component at an object is the diagonal matrix of the scalars `χ g`, `g` the degree of the
basis vector. -/
def charAut : 𝟭 (VecG k ω) ≅ 𝟭 (VecG k ω) :=
  NatIso.ofComponents (charIso ω χ) (fun f => charIso_naturality ω χ f)

theorem charAut_hom_app (X : VecG k ω) :
    (charAut ω χ).hom.app X = mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
      (fun i => (χ (X.deg i) : k)) := rfl

/-- The automorphism of a character is monoidal. -/
theorem charAut_hom_app_tensor (X Y : VecG k ω) :
    (charAut ω χ).hom.app (X ⊗ Y) = (charAut ω χ).hom.app X ⊗ₘ (charAut ω χ).hom.app Y := by
  rw [charAut_hom_app, charAut_hom_app, charAut_hom_app, tensorHom_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y⟩
  change ((χ (X.deg x * Y.deg y) : kˣ) : k) = (χ (X.deg x) : k) * (χ (Y.deg y) : k)
  rw [map_mul, Units.val_mul]

/-- The automorphism of a character with values of square `1` commutes with duals. -/
theorem rightAdjointMate_charAut_hom_app (hχ : ∀ g, χ g ^ 2 = 1) (X : VecG k ω) :
    ((charAut ω χ).hom.app X)ᘁ = (charAut ω χ).hom.app (Xᘁ : VecG k ω) := by
  refine rightAdjointMate_eq_of_whiskerRight_comp_evaluation _ _ ?_
  rw [charAut_hom_app, charAut_hom_app, mono_whiskerRight, whiskerLeft_mono]
  apply hom_ext
  rintro ⟨i, j⟩ ⟨⟩
  rw [mat_mono_comp, mat_mono_comp]
  by_cases hij : i = j
  · subst hij
    have h : χ (X.deg i)⁻¹ = χ (X.deg i) := by
      rw [map_inv, inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, ← sq, hχ]
    exact congrArg (· * _) (congrArg Units.val h)
  · have h0 : mat (ε_ X (Xᘁ : VecG k ω)) (i, j) PUnit.unit = 0 := by
      rw [mat_rightEv]
      exact if_neg hij
    change _ * mat (ε_ X (Xᘁ : VecG k ω)) (i, j) PUnit.unit =
      _ * mat (ε_ X (Xᘁ : VecG k ω)) (i, j) PUnit.unit
    rw [h0, mul_zero, mul_zero]

end Character

section CharacterTwist

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The twist `c g g` multiplied by a character `χ` with values of square `1` is a ribbon
structure. -/
theorem isRibbon_twist_trans_charAut (hχ : ∀ g, χ g ^ 2 = 1) :
    IsRibbon (twist ζ ≪≫ charAut (toCocycle ζ) χ) :=
  (isRibbon_twist ζ).trans (charAut_hom_app_tensor _ χ) (rightAdjointMate_charAut_hom_app _ χ hχ)

/-- The trace with respect to the twist multiplied by a character `χ`: the diagonal entry at
a basis vector of degree `g` is counted with the factor `χ g`. -/
theorem ribbonTrace_twist_trans_charAut {X : VecG k (toCocycle ζ)} (f : X ⟶ X) :
    ribbonTrace (twist ζ ≪≫ charAut (toCocycle ζ) χ) f =
      (∑ i : X.ι, mat f i i * (χ (X.deg i) : k)) • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [ribbonTrace_trans, ribbonTrace_twist, charAut_hom_app, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, mat_comp_mono]
  rfl

end CharacterTwist

section CharacterScalars

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The twist multiplied by a character `χ` is the scalar `c g g * χ g` on the one-dimensional
object `δ_g`. -/
theorem endScalar_twist_trans_charAut_single (g : G) :
    endScalar k ((twist ζ ≪≫ charAut (toCocycle ζ) χ).hom.app (single k (toCocycle ζ) g)) =
      ζ.1.2 g g * χ g := by
  have h : (twist ζ ≪≫ charAut (toCocycle ζ) χ).hom.app (single k (toCocycle ζ) g) =
      ((ζ.1.2 g g : k) * (χ g : k)) • 𝟙 (single k (toCocycle ζ) g) := by
    rw [Iso.trans_hom, NatTrans.comp_app, twist_hom_app, charAut_hom_app, mono_comp_mono]
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_smul_id_single]
    rfl
  rw [h]
  exact endScalar_smul_id k (id_single_ne_zero g) _

/-- For the twist multiplied by a character `χ`, the dimension of the one-dimensional object
`δ_g` is `χ g`. -/
theorem endScalar_ribbonDim_twist_trans_charAut_single (g : G) :
    endScalar k (ribbonDim (twist ζ ≪≫ charAut (toCocycle ζ) χ) (single k (toCocycle ζ) g)) =
      χ g := by
  rw [ribbonDim, ribbonTrace_twist_trans_charAut]
  have h : (∑ i : (single k (toCocycle ζ) g).ι,
      mat (𝟙 (single k (toCocycle ζ) g)) i i * (χ ((single k (toCocycle ζ) g).deg i) : k)) =
      χ g := by
    change ∑ _i : PUnit, mat (𝟙 (single k (toCocycle ζ) g)) _ _ * (χ g : k) = _
    simp
  rw [h]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- For the twist multiplied by a character `χ`, the dimension of the chosen simple object of
the class of `g` is `χ g`. -/
theorem endScalar_ribbonDim_twist_trans_charAut_out (g : G) :
    endScalar k (ribbonDim (twist ζ ≪≫ charAut (toCocycle ζ) χ)
      (simpleClassEquiv k (toCocycle ζ) g).out) = χ g := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  rw [ribbonDim_eq_of_iso _ e]
  exact endScalar_ribbonDim_twist_trans_charAut_single ζ χ g

end CharacterScalars

end VecG

end TensorCat
