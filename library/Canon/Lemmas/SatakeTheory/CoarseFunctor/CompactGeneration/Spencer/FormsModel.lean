import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Complex

/-!
# Complexes that corepresent forms with values in tensor products over an algebra

Let vector fields of a Lie–Rinehart ring `L` over `A` and functions from an `A`-algebra `S` on which
`L` acts be given in a ring `D`.  For an `S`-module `E` with an action of `L` and a module `K` over
`D` there are the forms on `L` over `A` with values in `E ⊗ K`, the tensor product over `S`.  They
are the maps to `K` from a chain complex of modules over `D`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.FormsModel`: a complex that corepresents the forms.
* `SatakeTheory.CoarseFunctor.Spencer.exists_formsModel`: it exists, with finite projective terms.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm
open SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Point
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Spencer

variable {A S L D : Type u} [CommRing A] [CommRing S] [Algebra A S] [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L S] [IsFlatConnection A L S] [Ring D]
  (ρ : ConstantAction A S L D)

/-- The scalars and the vector fields of a constant action. -/
def fieldAction : FieldAction A L D where
  coeff := ρ.coeff.comp (algebraMap A S)
  field := ρ.field
  field_smul := ρ.field_smul
  field_lie := ρ.field_lie
  field_mul_coeff x a := by
    have h : ρ.coeff ⁅x, (1 : S)⁆ = 0 := by
      have h := ρ.field_mul_coeff x 1
      rwa [map_one, mul_one, one_mul, left_eq_add] at h
    refine (ρ.field_mul_coeff x _).trans (congrArg _ ?_)
    rw [Algebra.algebraMap_eq_smul_one, IsFlatConnection.lie_smul, map_add, Algebra.smul_def a,
      map_mul, h, mul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one]
    rfl

/-- The representation on a module over `D` as a flat connection. -/
def toBase (K : ModuleCat.{u} D) : ρ.Representation K ≃ₗ[A] (fieldAction ρ).Connection K :=
  LinearEquiv.refl A (ρ.Representation K)

theorem toBase_map {K K' : ModuleCat.{u} D} (f : K ⟶ K') (κ : ρ.Representation K) :
    toBase ρ K' (ρ.map f.hom κ) = (fieldAction ρ).map f.hom (toBase ρ K κ) :=
  rfl

variable (E : Type u) [AddCommGroup E] [Module S E] [Module A E] [IsScalarTower A S E]

section Retract

variable {E} {n : ℕ} (f : (Fin n → S) →ₗ[S] E) (g : E →ₗ[S] Fin n → S)

/-- The coordinates of an element of the tensor product. -/
def tensorCoordinates (K : ModuleCat.{u} D) :
    E ⊗[S] ρ.Representation K →ₗ[A] (Fin n → A) ⊗[A] (fieldAction ρ).Connection K :=
  ∑ j, (TensorProduct.mk A (Fin n → A) ((fieldAction ρ).Connection K) (Pi.single j 1)).comp
    ((toBase ρ K).toLinearMap.comp (((TensorProduct.lid S (ρ.Representation K)).toLinearMap.comp
      (((LinearMap.proj j).comp g).rTensor _)).restrictScalars A))

theorem tensorCoordinates_tmul (K : ModuleCat.{u} D) (x : E) (κ : ρ.Representation K) :
    tensorCoordinates ρ g K (x ⊗ₜ κ) = ∑ j, Pi.single j (1 : A) ⊗ₜ[A] toBase ρ K (g x j • κ) := by
  simp [tensorCoordinates, LinearMap.sum_apply]

/-- The element of the tensor product with given coordinates. -/
def ofTensorCoordinates (K : ModuleCat.{u} D) :
    (Fin n → A) ⊗[A] (fieldAction ρ).Connection K →ₗ[A] E ⊗[S] ρ.Representation K :=
  TensorProduct.lift (∑ j, (LinearMap.proj j).smulRight
    (((TensorProduct.mk S E (ρ.Representation K) (f (Pi.single j 1))).restrictScalars A).comp
      (toBase ρ K).symm.toLinearMap))

theorem ofTensorCoordinates_tmul (K : ModuleCat.{u} D) (v : Fin n → A)
    (κ : (fieldAction ρ).Connection K) : ofTensorCoordinates ρ f K (v ⊗ₜ κ) =
      ∑ j, v j • f (Pi.single j 1) ⊗ₜ[S] (toBase ρ K).symm κ := by
  simp [ofTensorCoordinates, LinearMap.sum_apply]

theorem ofTensorCoordinates_tensorCoordinates (h : f ∘ₗ g = .id) (K : ModuleCat.{u} D)
    (t : E ⊗[S] ρ.Representation K) :
    ofTensorCoordinates ρ f K (tensorCoordinates ρ g K t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x κ =>
    have hx : ∑ j, g x j • (Pi.single j 1 : Fin n → S) = g x := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    have hj (j : Fin n) : ofTensorCoordinates ρ f K
        (Pi.single j (1 : A) ⊗ₜ[A] toBase ρ K (g x j • κ)) = f (g x j • Pi.single j 1) ⊗ₜ[S] κ := by
      rw [ofTensorCoordinates_tmul, Finset.sum_eq_single j (by simp +contextual) (by simp),
        Pi.single_eq_same, one_smul, f.map_smul, TensorProduct.smul_tmul,
        LinearEquiv.symm_apply_apply]
    rw [tensorCoordinates_tmul, map_sum, Finset.sum_congr rfl fun j _ => hj j,
      ← TensorProduct.sum_tmul, ← map_sum, hx]
    exact congrArg (· ⊗ₜ[S] κ) (LinearMap.congr_fun h x)
  | add s t hs ht => simp only [map_add, hs, ht]

variable {K K' : ModuleCat.{u} D} (u : K ⟶ K')

theorem tensorCoordinates_lTensor (t : E ⊗[S] ρ.Representation K) :
    tensorCoordinates ρ g K' ((ρ.map u.hom).lTensor E t) =
      ((fieldAction ρ).map u.hom).lTensor _ (tensorCoordinates ρ g K t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x κ =>
    rw [LinearMap.lTensor_tmul, tensorCoordinates_tmul, tensorCoordinates_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.lTensor_tmul, ← toBase_map ρ, (ρ.map u.hom).map_smul]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem ofTensorCoordinates_lTensor (t : (Fin n → A) ⊗[A] (fieldAction ρ).Connection K) :
    ofTensorCoordinates ρ f K' (((fieldAction ρ).map u.hom).lTensor _ t) =
      (ρ.map u.hom).lTensor E (ofTensorCoordinates ρ f K t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v κ =>
    obtain ⟨κ, rfl⟩ := (toBase ρ K).surjective κ
    rw [LinearMap.lTensor_tmul, ← toBase_map ρ, ofTensorCoordinates_tmul, ofTensorCoordinates_tmul,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (map_smul (((ρ.map u.hom).lTensor E).restrictScalars A) (v j)
      (f (Pi.single j 1) ⊗ₜ[S] κ)).symm
  | add s t hs ht => simp only [map_add, hs, ht]

end Retract

variable [Module.Finite A L] [Module.Projective A L]

/-- **Forms with values in `E ⊗ K` are corepresented** by a finite projective module over `D`. -/
theorem exists_equivariantFormsEquiv [Module.Finite S E] [Module.Projective S E] (p : ℕ) :
    ∃ (P : ModuleCat.{u} D) (e : ∀ K : ModuleCat.{u} D,
      (P ⟶ K) ≃+ (L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation K)),
    Module.Finite D P ∧ Projective P ∧ ∀ {K K' : ModuleCat.{u} D} (f : P ⟶ K) (g : K ⟶ K'),
      e K' (f ≫ g) = (((ρ.map g.hom).lTensor E).restrictScalars A).compAlternatingMap (e K f) := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective S E
  let e := spencerForms (fieldAction ρ) (Fin n → A) p
  obtain ⟨Q, ret, e', he'⟩ := exists_equiv_of_retract
    (F := fun K : ModuleCat.{u} D => L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation K)
    (fun K => AddMonoidHom.mk'
      (fun θ => (e K).symm ((tensorCoordinates ρ g K).compAlternatingMap θ)) fun θ θ' => by
        rw [LinearMap.compAlternatingMap_add, map_add])
    (fun K => AddMonoidHom.mk'
      (fun u => (ofTensorCoordinates ρ f K).compAlternatingMap (e K u)) fun u u' => by
        rw [map_add, LinearMap.compAlternatingMap_add])
    (fun K θ => AlternatingMap.ext fun v => by
      simp [ofTensorCoordinates_tensorCoordinates ρ f g h]) fun {K K'} u w => by
    refine (e K').injective (AlternatingMap.ext fun v => ?_)
    have h₁ := DFunLike.congr_fun (spencerForms_comp (fieldAction ρ) p u w) v
    have h₂ := DFunLike.congr_fun (spencerForms_comp (fieldAction ρ) p ((e K).symm
      ((tensorCoordinates ρ g K).compAlternatingMap
        ((ofTensorCoordinates ρ f K).compAlternatingMap (e K u)))) w) v
    refine Eq.trans ?_ h₂.symm
    simp only [AddMonoidHom.mk'_apply, AddEquiv.apply_symm_apply,
      LinearMap.compAlternatingMap_apply]
    refine (congrArg (fun t => tensorCoordinates ρ g K' (ofTensorCoordinates ρ f K' t)) h₁).trans ?_
    rw [LinearMap.compAlternatingMap_apply, ofTensorCoordinates_lTensor, tensorCoordinates_lTensor]
    exact congrArg _ (DFunLike.congr_fun ((e K).apply_symm_apply
      ((tensorCoordinates ρ g K).compAlternatingMap
        ((ofTensorCoordinates ρ f K).compAlternatingMap (e K u)))) v).symm
  refine ⟨Q, e', ?_, ret.projective, fun {K K'} u w => ?_⟩
  · refine Module.Finite.of_surjective ret.r.hom fun x => ⟨ret.i.hom x, ?_⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ret.retract) x
  · refine AlternatingMap.ext fun v => ?_
    rw [he', he', ← Category.assoc]
    have h₁ := DFunLike.congr_fun (spencerForms_comp (fieldAction ρ) p (ret.r ≫ u) w) v
    refine (congrArg (ofTensorCoordinates ρ f K') h₁).trans ?_
    exact ofTensorCoordinates_lTensor ρ f w _

variable [LieRingModule L E] [IsFlatConnection A L E] [IsEquivariantModule S L E]

omit [Module.Finite A L] [Module.Projective A L] in
/-- A chain complex the maps out of which are the forms with values in `E ⊗ K`. -/
structure FormsModel where
  /-- The complex. -/
  complex : ChainComplex (ModuleCat.{u} D) ℕ
  /-- The maps out of it are forms. -/
  forms (p : ℕ) (K : ModuleCat.{u} D) :
    (complex.X p ⟶ K) ≃+ (L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation K)
  forms_comp (p : ℕ) {K K' : ModuleCat.{u} D} (f : complex.X p ⟶ K) (g : K ⟶ K') :
    forms p K' (f ≫ g) =
      (((ρ.map g.hom).lTensor E).restrictScalars A).compAlternatingMap (forms p K f)
  forms_d (p : ℕ) {K : ModuleCat.{u} D} (f : complex.X p ⟶ K) :
    forms (p + 1) K (complex.d (p + 1) p ≫ f) = diff p (forms p K f)

/-- **Forms with values in `E ⊗ K` are the maps to `K` from a bounded complex of finite projective
modules** over `D`. -/
theorem exists_formsModel [Module.Finite S E] [Module.Projective S E] :
    ∃ X : FormsModel ρ E, (∀ p, Module.Finite D (X.complex.X p)) ∧
      (∀ p, Projective (X.complex.X p)) ∧ ∃ r : ℕ, ∀ p, r < p → Limits.IsZero (X.complex.X p) := by
  choose P e h₁ h₂ h using exists_equivariantFormsEquiv ρ E
  have hd (p : ℕ) {K K' : ModuleCat.{u} D} (f : P p ⟶ K) (g : K ⟶ K') :
      (e (p + 1) K').symm (diff p (e p K' (f ≫ g))) =
        (e (p + 1) K).symm (diff p (e p K f)) ≫ g := by
    rw [AddEquiv.symm_apply_eq, h, h, AddEquiv.apply_symm_apply]
    exact Point.diff_compAlternatingMap
      (g := ((ρ.map g.hom).lTensor E).restrictScalars A)
      (Fibres.map_lie (f := LinearMap.id) (fun _ _ => rfl) (ρ.map_lie g.hom)) p _
  refine ⟨⟨yonedaComplex (F := fun p K => L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation K)
    (fun _ _ => diff _) (fun p _ θ => diff_diff p θ) e hd, e, h, fun p K f => ?_⟩, h₁, h₂, ?_⟩
  · exact equiv_yonedaComplex_d
      (F := fun (p : ℕ) (K : ModuleCat.{u} D) => L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation K)
      (fun _ _ => diff _) (fun p _ θ => diff_diff p θ) e hd p f
  · obtain ⟨r, hr⟩ := exists_forall_form_eq_zero A L
    exact ⟨r, fun p hp => (Limits.IsZero.iff_id_eq_zero _).2
      ((e p _).injective ((hr p hp _).trans (hr p hp _).symm))⟩

end SatakeTheory.CoarseFunctor.Spencer

end
