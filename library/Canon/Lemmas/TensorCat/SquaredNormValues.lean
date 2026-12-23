/-
The two quantum traces of an isomorphism from an object to its double dual: values.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.TwistedPairing
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecTrace

/-!
# The two quantum traces of an isomorphism to the double dual

For an isomorphism `ψ : X ≅ Xᘁᘁ` in a linear monoidal category with right duals, let `d₊(ψ)` be
the quantum trace of `ψ` and `d₋(ψ)` the quantum trace of the dual of `ψ⁻¹`, both read as
scalars by `TensorCat.endScalar`. The product `d₊(ψ) d₋(ψ)` is the squared norm of `X` computed
with `ψ`; the statements of this file are about this product, written out, so that the file sits
below the definition of the squared norm.

* `TensorCat.quantumTrace_rightAdjointMate`, `TensorCat.quantumTrace_smul`: the quantum trace of
  a dual morphism as a loop, and linearity of the quantum trace.
* `TensorCat.fgModuleCat_endScalar_quantumTrace`,
  `TensorCat.fgModuleCat_endScalar_quantumTrace_rightAdjointMate`: for a vector space `V`, the
  canonical isomorphism `j : V ≅ Vᘁᘁ` and an endomorphism `f`, the quantum traces of `f ≫ j` and
  of the dual of `j⁻¹ ≫ f` are the trace of `f`.
* `TensorCat.IsRibbon.endScalar_quantumTrace_mul_eq`: for a ribbon structure `θ` and an object
  `X` whose endomorphisms are the scalars, `d₊(ψ) d₋(ψ) = dim(X)^2` for every `ψ`.
* `TensorCat.fgModuleCat_endScalar_quantumTrace_mul`: hence `d₊(ψ) d₋(ψ) = tr e · tr e⁻¹` for
  every `ψ : V ≅ Vᘁᘁ`, with `e = j⁻¹ ∘ ψ`; it is `1` when `V` has dimension one.
* `TensorCat.IsRibbon.endScalar_quantumTrace_mul_eq_one`: if moreover `X ⊗ X ≅ 𝟙`, the product
  is `1`.
* `TensorCat.fdRep_intUnits_endScalar_quantumTrace_mul`: the product is `1` for the simple
  representations of the group with two elements.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section QuantumTrace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [Field k] in
/-- The quantum trace of the dual of a morphism `g : Xᘁᘁ ⟶ X` is the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` closed by the coevaluation of `Xᘁ` and the evaluation of `X`. -/
theorem quantumTrace_rightAdjointMate {X : C} (g : ((Xᘁ : C)ᘁ : C) ⟶ X) :
    quantumTraceB (gᘁ) = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
  unfold quantumTraceB
  rw [rightAdjointMate_comp_evaluation]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The quantum trace is linear in the morphism. -/
theorem quantumTrace_smul (c : k) {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB (c • a) = c • quantumTraceB a := by
  unfold quantumTraceB
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end QuantumTrace

section Vec

variable (K : Type u) [Field K]

/-- In the category of finite-dimensional vector spaces, the quantum trace of an endomorphism
`f` of `V` followed by the canonical isomorphism `V ≅ Vᘁᘁ` is the trace of `f`. -/
theorem fgModuleCat_endScalar_quantumTrace (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    endScalar K (quantumTraceB (f ≫ (fgModuleCatDoubleDualIso K V).hom)) =
      LinearMap.trace K V f.hom.hom := by
  unfold quantumTraceB
  rw [fgModuleCat_loop_right]
  exact endScalar_smul_id K
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_unit_end (k := K))) _

/-- In the category of finite-dimensional vector spaces, the quantum trace of the dual of the
inverse of the canonical isomorphism `V ≅ Vᘁᘁ` followed by an endomorphism `f` of `V` is the
trace of `f`. -/
theorem fgModuleCat_endScalar_quantumTrace_rightAdjointMate (V : FGModuleCat.{u} K)
    (f : V ⟶ V) :
    endScalar K (quantumTraceB (((fgModuleCatDoubleDualIso K V).inv ≫ f)ᘁ)) =
      LinearMap.trace K V f.hom.hom := by
  rw [quantumTrace_rightAdjointMate, fgModuleCat_loop_left]
  exact endScalar_smul_id K
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_unit_end (k := K))) _

/-- In the category of finite-dimensional vector spaces, for every isomorphism `ψ : V ≅ Vᘁᘁ`
the product of the quantum traces of `ψ` and of the dual of `ψ⁻¹` is `tr e · tr e⁻¹`, where
`e = j⁻¹ ∘ ψ` is the automorphism of `V` that compares `ψ` with the canonical isomorphism
`j : V ≅ Vᘁᘁ`. -/
theorem fgModuleCat_endScalar_quantumTrace_mul (V : FGModuleCat.{u} K)
    (ψ : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K)) :
    endScalar K (quantumTraceB ψ.hom) * endScalar K (quantumTraceB (ψ.invᘁ)) =
      LinearMap.trace K V (ψ.hom ≫ (fgModuleCatDoubleDualIso K V).inv).hom.hom *
        LinearMap.trace K V ((fgModuleCatDoubleDualIso K V).hom ≫ ψ.inv).hom.hom := by
  have h1 : ψ.hom = (ψ.hom ≫ (fgModuleCatDoubleDualIso K V).inv) ≫
      (fgModuleCatDoubleDualIso K V).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : ψ.inv = (fgModuleCatDoubleDualIso K V).inv ≫
      ((fgModuleCatDoubleDualIso K V).hom ≫ ψ.inv) := by
    rw [Iso.inv_hom_id_assoc]
  conv_lhs => rw [h1, h2]
  rw [fgModuleCat_endScalar_quantumTrace, fgModuleCat_endScalar_quantumTrace_rightAdjointMate]

/-- In the category of finite-dimensional vector spaces, for a space `V` of dimension one and
every isomorphism `ψ : V ≅ Vᘁᘁ` the product of the quantum traces of `ψ` and of the dual of
`ψ⁻¹` is `1`. -/
theorem fgModuleCat_endScalar_quantumTrace_mul_of_finrank_eq_one (V : FGModuleCat.{u} K)
    (hV : Module.finrank K V = 1)
    (ψ : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K)) :
    endScalar K (quantumTraceB ψ.hom) * endScalar K (quantumTraceB (ψ.invᘁ)) = 1 := by
  rw [fgModuleCat_endScalar_quantumTrace_mul]
  set f : V ⟶ V := ψ.hom ≫ (fgModuleCatDoubleDualIso K V).inv with hf
  set g : V ⟶ V := (fgModuleCatDoubleDualIso K V).hom ≫ ψ.inv with hg
  have hfg : f ≫ g = 𝟙 V := by
    rw [hf, hg, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hV f.hom.hom
  obtain ⟨b, hb, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hV g.hom.hom
  have hcomp : g.hom.hom ∘ₗ f.hom.hom = LinearMap.id :=
    congrArg (fun t : V ⟶ V => t.hom.hom) hfg
  have hab : (b * a) • (LinearMap.id : V →ₗ[K] V) = LinearMap.id := by
    have h := hcomp
    rw [ha, hb, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_id, smul_smul] at h
    exact h
  have htr := congrArg (LinearMap.trace K V) hab
  rw [map_smul, LinearMap.trace_id, hV, Nat.cast_one, smul_eq_mul, mul_one] at htr
  rw [ha, hb, map_smul, map_smul, LinearMap.trace_id, hV, Nat.cast_one, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, mul_comm]
  exact htr

section LinearEquiv

variable {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- For a linear automorphism `e` of a finite-dimensional vector space `V`, the quantum trace
of `e` followed by the canonical isomorphism `V ≅ Vᘁᘁ` is the trace of `e`. -/
theorem fgModuleCat_endScalar_quantumTrace_linearEquiv (e : V ≃ₗ[K] V) :
    endScalar K (quantumTraceB
      (e.toFGModuleCatIso ≪≫ fgModuleCatDoubleDualIso K (FGModuleCat.of K V)).hom) =
      LinearMap.trace K V e.toLinearMap :=
  fgModuleCat_endScalar_quantumTrace K (FGModuleCat.of K V) e.toFGModuleCatIso.hom

/-- For a linear automorphism `e` of a finite-dimensional vector space `V`, the quantum trace
of the dual of the inverse of `e` followed by the canonical isomorphism `V ≅ Vᘁᘁ` is the trace
of the inverse of `e`. -/
theorem fgModuleCat_endScalar_quantumTrace_rightAdjointMate_linearEquiv (e : V ≃ₗ[K] V) :
    endScalar K (quantumTraceB
      ((e.toFGModuleCatIso ≪≫ fgModuleCatDoubleDualIso K (FGModuleCat.of K V)).invᘁ)) =
      LinearMap.trace K V e.symm.toLinearMap :=
  fgModuleCat_endScalar_quantumTrace_rightAdjointMate K (FGModuleCat.of K V)
    e.toFGModuleCatIso.inv

end LinearEquiv

/-- Multiplication by a nonzero scalar `a` on the line `K` has trace `a`. -/
theorem trace_smulOfNeZero (a : K) (ha : a ≠ 0) :
    LinearMap.trace K K (LinearEquiv.smulOfNeZero K K a ha).toLinearMap = a := by
  change LinearMap.trace K K (a • LinearMap.id) = a
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- The inverse of multiplication by a nonzero scalar `a` on the line `K` has trace `a⁻¹`. -/
theorem trace_smulOfNeZero_symm (a : K) (ha : a ≠ 0) :
    LinearMap.trace K K (LinearEquiv.smulOfNeZero K K a ha).symm.toLinearMap = a⁻¹ := by
  change LinearMap.trace K K (a⁻¹ • LinearMap.id) = a⁻¹
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

end Vec

section Ribbon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Let `θ` be a ribbon structure on a linear braided category with duals whose unit object has
the scalars as endomorphisms, and let `X` be an object whose endomorphisms are the scalars. For
every isomorphism `ψ : X ≅ Xᘁᘁ` the product of the quantum traces of `ψ` and of the dual of
`ψ⁻¹` is the square of the dimension of `X`. -/
theorem IsRibbon.endScalar_quantumTrace_mul_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceB ψ.hom) * endScalar k (quantumTraceB (ψ.invᘁ)) =
      endScalar k (ribbonDim θ X) ^ 2 := by
  -- the isomorphism `u_X ∘ θ_X`
  let ψ₀ : X ≅ ((Xᘁ : C)ᘁ : C) := PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X)
  have hψ₀ : θ.hom.app X ≫ drinfeldMorphism X = ψ₀.hom := twist_comp_drinfeldMorphism θ X
  -- its two quantum traces are the dimension of `X`
  have hplus : quantumTraceB ψ₀.hom = ribbonDim θ X := by
    rw [← hψ₀]
    unfold ribbonDim ribbonTrace
    rw [Category.id_comp]
  have hminus : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ₀.inv ≫ ε_ X (Xᘁ : C) =
      ribbonDim θ X := by
    rw [← h.leftTrace_id X, ← Category.assoc]
    change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁
      (rightDualIso (twistedPairing θ X) HasRightDual.exact).inv) ≫ ε_ X (Xᘁ : C) = _
    rw [PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv]
    unfold Pivotal.leftTrace
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  -- `ψ` is a scalar multiple of `ψ₀`
  set c : k := endScalar k (ψ.hom ≫ ψ₀.inv) with hc
  have hcid : c • 𝟙 X = ψ.hom ≫ ψ₀.inv := endScalar_smul_id_eq hX _
  have hhom : ψ.hom = c • ψ₀.hom := by
    rw [← Category.id_comp ψ₀.hom, ← Linear.smul_comp, hcid, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hhom
    have : 𝟙 X = 0 := by rw [← ψ.hom_inv_id, hhom, Limits.zero_comp]
    exact id_ne_zero_of_bijective_algebraMap hX this
  have hinv : ψ.inv = c⁻¹ • ψ₀.inv := by
    have h1 : ψ₀.inv = c • ψ.inv := by
      have : ψ₀.inv ≫ ψ.hom = c • 𝟙 _ := by
        rw [hhom, Linear.comp_smul, Iso.inv_hom_id]
      calc ψ₀.inv = (ψ₀.inv ≫ ψ.hom) ≫ ψ.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = c • ψ.inv := by rw [this, Linear.smul_comp, Category.id_comp]
    rw [h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [quantumTrace_rightAdjointMate, hhom, hinv, quantumTrace_smul, hplus,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hminus,
    endScalar_smul hu, endScalar_smul hu]
  field_simp

/-- Let `θ` be a ribbon structure on a linear braided category with duals whose unit object has
the scalars as endomorphisms, and let `X` be an object whose endomorphisms are the scalars and
whose tensor square is isomorphic to the unit object. For every isomorphism `ψ : X ≅ Xᘁᘁ` the
product of the quantum traces of `ψ` and of the dual of `ψ⁻¹` is `1`. -/
theorem IsRibbon.endScalar_quantumTrace_mul_eq_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (e : X ⊗ X ≅ 𝟙_ C)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceB ψ.hom) * endScalar k (quantumTraceB (ψ.invᘁ)) = 1 := by
  rw [h.endScalar_quantumTrace_mul_eq k hu hX ψ, sq, ← endScalar_comp hu,
    ← ribbonDim_tensor h.1, ribbonDim_eq_of_iso θ e, ribbonDim_unit θ h.1.app_unit]
  exact endScalar_id k (id_ne_zero_of_bijective_algebraMap hu)

end Ribbon

section IntUnits

variable (K : Type) [Field K]

/-- Over a field in which `2 ≠ 0`, for every simple representation `X` of the group `ℤˣ` with
two elements and every isomorphism `ψ : X ≅ Xᘁᘁ`, the product of the quantum traces of `ψ` and
of the dual of `ψ⁻¹` is `1`: the tensor square of `X` is the unit object. -/
theorem fdRep_intUnits_endScalar_quantumTrace_mul (X : FDRep K ℤˣ) [Simple X]
    (ψ : X ≅ ((Xᘁ : FDRep K ℤˣ)ᘁ : FDRep K ℤˣ)) :
    endScalar K (quantumTraceB ψ.hom) * endScalar K (quantumTraceB (ψ.invᘁ)) = 1 := by
  have key : ∀ χ : ℤˣ →* K, χ * χ = 1 → Nonempty (X ≅ characterLine χ) →
      endScalar K (quantumTraceB ψ.hom) * endScalar K (quantumTraceB (ψ.invᘁ)) = 1 := by
    rintro χ hχ ⟨e⟩
    obtain ⟨t⟩ := characterLine_tensor_iso_unit hχ
    have := characterLine_simple χ
    have hL : Function.Bijective (algebraMap K (End (characterLine χ))) :=
      bijective_algebraMap_end_of_forall_exists_smul (id_nonzero (characterLine χ))
        fun f => ⟨_, (characterLine_end_eq_smul χ f).symm⟩
    exact IsRibbon.endScalar_quantumTrace_mul_eq_one K isRibbon_refl_of_symmetric
      (fdRep_unit_end_bijective K ℤˣ) (bijective_algebraMap_end_of_iso hL e.symm)
      ((e ⊗ᵢ e) ≪≫ t) ψ
  rcases fdRep_intUnits_simple_iso K X with h | h
  · exact key 1 (one_mul 1) h
  · exact key (intUnitsSign K) (intUnitsSign_mul_self K) h

end IntUnits

end TensorCat
