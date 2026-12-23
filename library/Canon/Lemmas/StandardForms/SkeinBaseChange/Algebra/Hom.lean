/-
Morphisms after extension of scalars to the field of fractions.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.FractionKernel
import Canon.StandardForms.SkeinBaseChange.ExtendScalars
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Morphisms after extension of scalars to the field of fractions

For an integral domain `k` with field of fractions `L`, extension of scalars on the objects of
`Rep_q(G)` that are free of finite rank is faithful, every morphism between extended objects
becomes an extended morphism after multiplication by a nonzero element of `k`, and so the
morphisms between extended objects are the extensions of scalars of the morphisms.

## Main results

* `StandardForms.SkeinBaseChange.extendScalars_map_injective`: faithfulness.
* `StandardForms.SkeinBaseChange.exists_smul_eq_extendScalars_map`: denominators.
* `StandardForms.SkeinBaseChange.exists_homBaseChangeEquiv`: `L ⊗ Hom(X, Y) ≃ Hom(L ⊗ X, L ⊗ Y)`.
-/

universe u

open CategoryTheory TensorProduct QuantumGroup

noncomputable section

namespace StandardForms.SkeinBaseChange

section Module

variable {k L : Type*} [CommRing k] [IsDomain k] [Field L] [Algebra k L] [IsFractionRing k L]

/-- A vector of a module with scalars extended to the field of fractions is, up to a nonzero
denominator, the image of a vector of the module. -/
theorem exists_smul_eq_one_tmul {W : Type*} [AddCommGroup W] [Module k W] (t : L ⊗[k] W) :
    ∃ c : k, c ≠ 0 ∧ ∃ w : W, algebraMap k L c • t = 1 ⊗ₜ[k] w := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul a w =>
    obtain ⟨x, d, hd, rfl⟩ := IsFractionRing.div_surjective k a
    refine ⟨d, nonZeroDivisors.ne_zero hd, x • w, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_one, mul_div_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective k L)).2 (nonZeroDivisors.ne_zero hd)
  | add s t hs ht =>
    obtain ⟨c, hc, v, hv⟩ := hs
    obtain ⟨d, hd, w, hw⟩ := ht
    refine ⟨c * d, mul_ne_zero hc hd, d • v + c • w, ?_⟩
    rw [smul_add, map_mul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, ← hv, ← hw, ← algebraMap_smul L d, ← algebraMap_smul L c,
      smul_smul, smul_smul, mul_comm (algebraMap k L c)]

/-- A linear map between extended modules with a finitely generated free source is, up to a
nonzero denominator, the extension of a linear map. -/
theorem exists_smul_eq_baseChange {V W : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] (g : L ⊗[k] V →ₗ[L] L ⊗[k] W) :
    ∃ c : k, c ≠ 0 ∧ ∃ f : V →ₗ[k] W, algebraMap k L c • g = f.baseChange L := by
  classical
  let b := Module.Free.chooseBasis k V
  choose c hc w hw using fun i => exists_smul_eq_one_tmul (g (1 ⊗ₜ[k] b i))
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => hc i,
    b.constr k fun i => (∏ j ∈ Finset.univ.erase i, c j) • w i,
    (Algebra.TensorProduct.basis L b).ext fun i => ?_⟩
  rw [Algebra.TensorProduct.basis_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    Module.Basis.constr_basis, TensorProduct.tmul_smul, ← hw, ← algebraMap_smul L (∏ j ∈ Finset.univ.erase i, c j), smul_smul,
    ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

omit [IsDomain k] in
/-- Two linear maps into a flat module with the same extension to the field of fractions are
equal. -/
theorem baseChange_injective {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module.Flat k W] {f g : V →ₗ[k] W} (h : f.baseChange L = g.baseChange L) :
    f = g := by
  have : FaithfulSMul k L :=
    (faithfulSMul_iff_algebraMap_injective k L).2 (IsFractionRing.injective k L)
  refine LinearMap.ext fun v => Module.Flat.tensorProduct_mk_injective k W L ?_
  simpa using LinearMap.congr_fun h (1 ⊗ₜ[k] v)

end Module

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] [IsDomain k] {q : kˣ}
  {L : Type u} [Field L] [Algebra k L] [IsFractionRing k L]

omit [IsDomain k] in
/-- Extension of scalars to the field of fractions is faithful on the objects that are free of
finite rank. -/
theorem extendScalars_map_injective {X Y : FreeLusztigRep G k q} {f g : X ⟶ Y}
    (h : (extendScalars G q L).map f = (extendScalars G q L).map g) : f = g :=
  ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (baseChange_injective (congrArg (fun e => e.hom.1) h)))

/-- **Denominators of morphisms.** A morphism between objects with scalars extended to the field
of fractions becomes the extension of a morphism after multiplication by a nonzero element of
the ring. -/
theorem exists_smul_eq_extendScalars_map {X Y : FreeLusztigRep G k q}
    (g : (extendScalars G q L).obj X ⟶ (extendScalars G q L).obj Y) :
    ∃ c : k, c ≠ 0 ∧ ∃ f : X ⟶ Y, algebraMap k L c • g = (extendScalars G q L).map f := by
  obtain ⟨c, hc, f, hf⟩ := exists_smul_eq_baseChange (V := X.obj.V) (W := Y.obj.V) g.hom.1
  have : FaithfulSMul k L :=
    (faithfulSMul_iff_algebraMap_injective k L).2 (IsFractionRing.injective k L)
  have hr : ∀ u : Uq.lusztigForm ℤ ℚ G.latticeDatum,
      f ∘ₗ X.obj.ρ (RestrictedUq.ofLusztigForm G.latticeDatum k q u) =
        Y.obj.ρ (RestrictedUq.ofLusztigForm G.latticeDatum k q u) ∘ₗ f := fun u =>
    baseChange_injective (L := L) (by
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, ← hf,
        ← extendRep_ofLusztigForm, ← extendRep_ofLusztigForm]
      exact (LinearMap.smul_comp _ g.hom.1 _).trans
        ((congrArg (algebraMap k L c • ·) (g.hom.2.1 _)).trans
          (LinearMap.comp_smul _ _ g.hom.1).symm))
  have hw : ∀ x, ∀ v ∈ X.obj.weight x, f v ∈ Y.obj.weight x := fun x v hv => by
    have hm : (1 : L) ⊗ₜ[k] f v ∈ Y.obj.fractionWeight L x := by
      rw [← LinearMap.baseChange_tmul, ← hf]
      exact Submodule.smul_mem _ _ (g.hom.2.2 x _ (Submodule.tmul_mem_baseChange_of_mem 1 hv))
    have h1 := Y.obj.baseChange_proj_of_mem hm
    rw [LinearMap.baseChange_tmul] at h1
    rw [← Module.Flat.tensorProduct_mk_injective k Y.obj.V L h1]
    exact Y.obj.proj_mem x _
  exact ⟨c, hc, ObjectProperty.homMk ⟨f, isRepHom_of_ofLusztigForm k hr, hw⟩,
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext hf)⟩

omit [IsDomain k] [IsFractionRing k L] in
/-- Extension of scalars multiplies by the image of the scalar. -/
theorem extendScalars_map_smul {X Y : FreeLusztigRep G k q} (c : k) (f : X ⟶ Y) :
    (extendScalars G q L).map (c • f) = algebraMap k L c • (extendScalars G q L).map f := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext ?_)
  show (c • f.hom.1).baseChange L = algebraMap k L c • f.hom.1.baseChange L
  rw [LinearMap.baseChange_smul, algebraMap_smul]

/-- **The morphisms between extended objects** are the extensions of scalars of the morphisms:
`a ⊗ f ↦ a • (1 ⊗ f)` is an isomorphism `L ⊗ Hom(X, Y) ≃ Hom(L ⊗ X, L ⊗ Y)`. -/
theorem exists_homBaseChangeEquiv (X Y : FreeLusztigRep G k q) :
    ∃ e : L ⊗[k] (X ⟶ Y) ≃ₗ[L] ((extendScalars G q L).obj X ⟶ (extendScalars G q L).obj Y),
      ∀ (a : L) (f : X ⟶ Y), e (a ⊗ₜ[k] f) = a • (extendScalars G q L).map f := by
  let : Module k ((extendScalars G q L).obj X ⟶ (extendScalars G q L).obj Y) :=
    Module.compHom _ (algebraMap k L)
  have : IsScalarTower k L ((extendScalars G q L).obj X ⟶ (extendScalars G q L).obj Y) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let m : (X ⟶ Y) →ₗ[k] ((extendScalars G q L).obj X ⟶ (extendScalars G q L).obj Y) :=
    { toFun := (extendScalars G q L).map
      map_add' := fun f g => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (LinearMap.baseChange_add f.hom.1 g.hom.1))
      map_smul' := fun c f => extendScalars_map_smul c f }
  refine ⟨LinearEquiv.ofBijective (m.liftBaseChange L) ⟨?_, ?_⟩, fun a f => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨c, hc, f, hf⟩ := exists_smul_eq_one_tmul t
    have h0 := congrArg (m.liftBaseChange L) hf
    rw [map_smul, ht, smul_zero, LinearMap.liftBaseChange_tmul, one_smul] at h0
    have hf0 : f = 0 := extendScalars_map_injective (h0.symm.trans (map_zero m).symm)
    rw [hf0, TensorProduct.tmul_zero, smul_eq_zero] at hf
    exact hf.resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective k L)).2 hc)
  · intro g
    obtain ⟨c, hc, f, hf⟩ := exists_smul_eq_extendScalars_map g
    refine ⟨(algebraMap k L c)⁻¹ ⊗ₜ[k] f, ?_⟩
    rw [LinearMap.liftBaseChange_tmul]
    exact (congrArg ((algebraMap k L c)⁻¹ • ·) hf).symm.trans
      (inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective k L)).2 hc) g)
  · exact LinearMap.liftBaseChange_tmul L m a f

end StandardForms.SkeinBaseChange

end
