import Canon.DerivedGeometry.BarCosimplicialAlgebra
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.MainEquivalence.Isogeny

/-!
# The Lie algebras of isogenous groups

In characteristic zero an isogeny of connected reductive groups is an isomorphism on Lie algebras,
compatible with the adjoint representations.  So it matches the roots, the positive roots, the
simple roots and the coroots of the two groups.

## Main results

* `MainEquivalence.IsIsogeny.bijective_map`: the differential is bijective.
* `MainEquivalence.IsIsogeny.coact_map`: it respects the adjoint representations.
* `MainEquivalence.IsIsogeny.isCoroot_comp`: the coroots.
* `MainEquivalence.IsIsogeny.image_simpleRoots`: the simple roots.
* `MainEquivalence.IsIsogeny.image_positiveRoots`: the positive roots.
-/

noncomputable section

open RootPairing Set HopfAlgebra WithConv TensorProduct DerivedGeometry

universe u

namespace MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The coroot of a root is a non-zero additive map. -/
theorem corootMap_ne_zero {ι Y : Type u} [AddCommGroup Y] (R : RootDatum ι X Y) (i : ι) :
    corootMap k R i ≠ 0 := fun h0 ↦ by
  have h2 := DFunLike.congr_fun h0 (R.root i)
  rw [corootMap_apply, root_coroot'_eq_pairing, pairing_same] at h2
  norm_num at h2

variable [ConnectedSpace (PrimeSpectrum H)]

/-- A pinned connected reductive group has a root decomposition and a triangular frame with its
vectors. -/
theorem exists_decomposition (hH : IsReductive k H) (P : Pinning k H X) :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (b : R.Base)
      (F : RootDecomposition P.torus R) (T : TriangularFrame P.torus b), R.IsReduced ∧
      P.borel = F.borelIdeal b ∧ P.HasBasedRootDatum R b ∧
      ∀ i : b.support, T.e i = P.rootVector (R.root i) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, hι, R, -, hred, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb, hR⟩ := F.exists_hasBasedRootDatum
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F hR
  exact ⟨ι, hι, R, b, F, T, hred, hb, hR, congrFun hT⟩

/-- The positive roots are the least set of roots that contains the simple roots and is closed
under the addition of simple roots. -/
theorem positiveRoots_subset_of_add (hH : IsReductive k H) (P : Pinning k H X) {S : Set X}
    (hs : P.simpleRoots ⊆ S)
    (hadd : ∀ α ∈ S, ∀ β ∈ P.simpleRoots, α + β ∈ P.roots → α + β ∈ S) : P.positiveRoots ⊆ S := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, b, F, -, hred, hb, hR, -⟩ := exists_decomposition hH P
  rw [F.positiveRoots_eq hb]
  rintro _ ⟨i, hi, rfl⟩
  exact Base.IsPos.induction_on_add (p := fun i ↦ R.root i ∈ S) hi
    (fun j hj ↦ hs (hR.image_support ▸ mem_image_of_mem _ hj)) fun i j m hm hiS hj ↦ hm ▸
      hadd _ hiS _ (hR.image_support ▸ mem_image_of_mem _ hj) (hm ▸ hR.range_root ▸ ⟨m, rfl⟩)

/-- A root that is a sum of positive roots is positive. -/
theorem add_mem_positiveRoots (hH : IsReductive k H) (P : Pinning k H X) {α β : X}
    (hα : α ∈ P.positiveRoots) (hβ : β ∈ P.positiveRoots) (h : α + β ∈ P.roots) :
    α + β ∈ P.positiveRoots := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, b, F, -, hred, hb, hR, -⟩ := exists_decomposition hH P
  rw [F.positiveRoots_eq hb] at hα hβ ⊢
  obtain ⟨i, hi, rfl⟩ := hα
  obtain ⟨j, hj, rfl⟩ := hβ
  obtain ⟨m, hm⟩ := hR.range_root.symm ▸ h
  exact ⟨m, Base.IsPos.add hi hj hm, hm⟩

end General

namespace IsIsogeny

section Adjoint

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂]

/-- A homomorphism of affine groups respects conjugation. -/
theorem conjugationAlgHom_comp (φ : H₂ →ₐc[k] H₁) :
    (conjugationAlgHom k H₁).comp (φ : H₂ →ₐ[k] H₁) =
      (Algebra.TensorProduct.map (φ : H₂ →ₐ[k] H₁) (φ : H₂ →ₐ[k] H₁)).comp
        (conjugationAlgHom k H₂) := by
  have hp (g : H₁ →ₐ[k] H₁ ⊗[k] H₁) : Units.map (pullbackPoints φ _) (Points.ofAlgHom k H₁ g) =
      Points.ofAlgHom k H₂ (g.comp (φ : H₂ →ₐ[k] H₁)) :=
    Points.val_injective (by rw [Points.val_ofAlgHom, Units.coe_map, Points.val_ofAlgHom]; rfl)
  have h₁ := congrArg (Units.map (pullbackPoints φ _))
    (comp_conjugationAlgHom (AlgHom.id k (H₁ ⊗[k] H₁)))
  rw [map_mul, map_mul, map_inv, hp, hp, hp, AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp,
    ← Algebra.TensorProduct.map_comp_includeLeft (φ : H₂ →ₐ[k] H₁) (φ : H₂ →ₐ[k] H₁),
    ← Algebra.TensorProduct.map_comp_includeRight (φ : H₂ →ₐ[k] H₁) (φ : H₂ →ₐ[k] H₁),
    ← comp_conjugationAlgHom] at h₁
  simpa only [Points.val_ofAlgHom] using
    congrArg (fun g : Points k H₂ (H₁ ⊗[k] H₁) ↦ g.val.ofConv) h₁

/-- The differential of a homomorphism respects the adjoint representations. -/
theorem coact_map [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] (φ : H₂ →ₐc[k] H₁)
    (ξ : PointDerivation k H₁) :
    (PointDerivation.map φ : PointDerivation k H₁ →ₗ[k] PointDerivation k H₂).rTensor H₁
      ((adjointComodule k H₁).coact ξ) =
      ((adjointComodule k H₂).restrict φ.toCoalgHom).coact (PointDerivation.map φ ξ) := by
  refine evalTensor_injective (LinearMap.ext fun a ↦ ?_)
  have h₁ : ∀ t : PointDerivation k H₁ ⊗[k] H₁, evalTensor k H₂ H₁
      ((PointDerivation.map φ : PointDerivation k H₁ →ₗ[k] PointDerivation k H₂).rTensor H₁ t) a =
        evalTensor k H₁ H₁ t (φ a) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η b => simp
  have h₂ : ∀ t : PointDerivation k H₂ ⊗[k] H₂, evalTensor k H₂ H₁
      (φ.toCoalgHom.toLinearMap.lTensor _ t) a = φ (evalTensor k H₂ H₂ t a) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η b => simp; rfl
  have h₃ : ∀ t : H₂ ⊗[k] H₂, TensorProduct.lid k H₁ ((PointDerivation.toForm k H₁ ξ).rTensor H₁
      (Algebra.TensorProduct.map (φ : H₂ →ₐ[k] H₁) (φ : H₂ →ₐ[k] H₁) t)) =
        φ (TensorProduct.lid k H₂
          ((PointDerivation.toForm k H₂ (PointDerivation.map φ ξ)).rTensor H₂ t)) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  refine (h₁ _).trans (((LinearMap.congr_fun (evalTensor_adjointCoact ξ) _).trans ?_).trans
    (h₂ _).symm)
  refine Eq.trans ?_ (congrArg φ (LinearMap.congr_fun (evalTensor_adjointCoact _) a).symm)
  rw [conjugatedForm_apply, conjugatedForm_apply, ← h₃]
  exact congrArg (fun t ↦ TensorProduct.lid k H₁ ((PointDerivation.toForm k H₁ ξ).rTensor H₁ t))
    (DFunLike.congr_fun (conjugationAlgHom_comp φ) a)

end Adjoint

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

/-- The differential on the Lie algebra of the torus. -/
theorem map_torusLie (h : IsIsogeny P₁ P₂ φ f) (l : X₁ →+ k) :
    PointDerivation.map φ (torusLie P₁.torus l) = torusLie P₂.torus (l.comp f) :=
  PointDerivation.ext fun a ↦ by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, h.torus_apply,
      characterForm_mapDomainBialgHom]

/-- The differential maps the vectors of the pinnings to each other. -/
theorem map_rootVector (h : IsIsogeny P₁ P₂ φ f) (α : X₂) :
    PointDerivation.map φ (P₁.rootVector (f α)) = P₂.rootVector α :=
  PointDerivation.ext fun a ↦ h.rootVector_apply α a

variable [CharZero k]

/-- Additive maps on the character lattices to the field are extended in exactly one way. -/
theorem bijective_comp (h : IsIsogeny P₁ P₂ φ f) :
    Function.Bijective fun l : X₁ →+ k ↦ l.comp f := by
  have := h.finite_quotient
  have hn : (f.range.index : k) ≠ 0 := Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite
  choose g hg using fun x ↦ AddSubgroup.nsmul_index_mem f.range x
  refine ⟨fun l m hlm ↦ AddMonoidHom.ext fun x ↦ mul_left_cancel₀ hn ?_, fun l ↦ ?_⟩
  · rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← hg]
    exact DFunLike.congr_fun hlm (g x)
  · refine ⟨AddMonoidHom.mk' (fun x ↦ (f.range.index : k)⁻¹ * l (g x)) fun x y ↦ ?_,
      AddMonoidHom.ext fun x ↦ ?_⟩
    · rw [← mul_add, ← map_add]
      congr 2
      exact h.injective (by rw [map_add, hg, hg, hg, nsmul_add])
    · have hx : g (f x) = f.range.index • x := h.injective (by rw [hg, map_nsmul])
      change (f.range.index : k)⁻¹ * l (g (f x)) = l x
      rw [hx, map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The differential does not kill vectors with a non-zero bracket in the torus. -/
theorem map_ne_zero (h : IsIsogeny P₁ P₂ φ f) {x y : PointDerivation k H₁} {l : X₁ →+ k}
    (hl : l ≠ 0) (hxy : ⁅x, y⁆ = torusLie P₁.torus l) :
    PointDerivation.map φ x ≠ 0 ∧ PointDerivation.map φ y ≠ 0 := by
  have key : ⁅PointDerivation.map φ x, PointDerivation.map φ y⁆ ≠ 0 := fun h0 ↦ hl <| by
    rw [← LieHom.map_lie, hxy, h.map_torusLie] at h0
    exact h.bijective_comp.1 (torusLieHom_injective P₂.torus P₂.torus_surjective
      (h0.trans (map_zero (torusLieHom P₂.torus)).symm))
  exact ⟨fun h0 ↦ key (by rw [h0, zero_lie]), fun h0 ↦ key (by rw [h0, lie_zero])⟩

/-- The differential on the eigenvectors of the torus. -/
theorem lie_torusLie_map (h : IsIsogeny P₁ P₂ φ f) {α : X₂} {ξ : PointDerivation k H₁}
    (hξ : ∀ l : X₁ →+ k, ⁅torusLie P₁.torus l, ξ⁆ = l (f α) • ξ) (l : X₂ →+ k) :
    ⁅torusLie P₂.torus l, PointDerivation.map φ ξ⁆ = l α • PointDerivation.map φ ξ := by
  obtain ⟨l, rfl⟩ := h.bijective_comp.2 l
  exact (congrArg (⁅·, PointDerivation.map φ ξ⁆) (h.map_torusLie l)).symm.trans <|
    (LieHom.map_lie _ _ _).symm.trans <| (congrArg _ (hξ l)).trans (map_smul _ _ _)

variable [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]

omit [ConnectedSpace (PrimeSpectrum H₂)] in
/-- An isogeny matches the simple roots. -/
theorem image_simpleRoots (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) :
    f '' P₂.simpleRoots = P₁.simpleRoots := by
  obtain ⟨ι, -, R, b, F, T, -, -, hR, hT⟩ := exists_decomposition h₁ P₁
  refine subset_antisymm ?_ fun β hβ ↦ ?_
  · rintro _ ⟨α, hα, rfl⟩
    refine (P₁.rootVector_ne_zero_iff _).1 fun h0 ↦ (P₂.rootVector_ne_zero_iff α).2 hα ?_
    rw [← h.map_rootVector, h0, map_zero]
  · obtain ⟨α, rfl⟩ := h.simpleRoots_subset hβ
    obtain ⟨i, hi, hiα⟩ : f α ∈ R.root '' b.support := hR.image_support ▸ hβ
    refine ⟨α, (P₂.rootVector_ne_zero_iff α).1 ?_, rfl⟩
    rw [← h.map_rootVector, ← hiα, ← hT ⟨i, hi⟩]
    exact (h.map_ne_zero (corootMap_ne_zero R i) ((T.lie_e_f ⟨i, hi⟩ ⟨i, hi⟩).trans
      (if_pos rfl))).1

omit [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The differential of an isogeny is injective. -/
theorem injective_map (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) :
    Function.Injective (PointDerivation.map φ) := by
  obtain ⟨ι, _, R, b, F, -⟩ := exists_decomposition h₁ P₁
  have := Fintype.ofFinite ι
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
  have key := F.component_mem
    (W := LinearMap.ker (PointDerivation.map φ : PointDerivation k H₁ →ₗ[k] PointDerivation k H₂))
    (fun m η hη ↦ LinearMap.mem_ker.2 <| (LieHom.map_lie _ _ _).trans <| by
      rw [show PointDerivation.map φ η = 0 from hη, lie_zero]) hξ
  have hl : l = 0 := h.bijective_comp.1 <| torusLieHom_injective P₂.torus P₂.torus_surjective <|
    (h.map_torusLie l).symm.trans <| key.1.trans
      ((map_zero (torusLieHom P₂.torus)).symm.trans (by simp))
  have hc : ∀ i, c i = 0 := fun i ↦ by
    have hi : c i • PointDerivation.map φ (F.rootVec i) = 0 :=
      (map_smul _ _ _).symm.trans (key.2 i)
    exact (smul_eq_zero.1 hi).resolve_right
      (h.map_ne_zero (corootMap_ne_zero R i) (F.lie_neg i)).1
  simp only [hl, hc, zero_smul, Finset.sum_const_zero, add_zero]
  exact map_zero (torusLieHom P₁.torus)

/-- **The differential of an isogeny is bijective.** -/
theorem bijective_map (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f) :
    Function.Bijective (PointDerivation.map φ) := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  obtain ⟨ι₁, _, R₁, b₁, F₁, T₁, -, -, hR₁, hT₁⟩ := exists_decomposition h₁ P₁
  obtain ⟨ι₂, _, R₂, b₂, F₂, T₂, -, -, hR₂, hT₂⟩ := exists_decomposition h₂ P₂
  refine ⟨h.injective_map h₁, fun η ↦ ?_⟩
  have key : LieSubalgebra.lieSpan k (PointDerivation k H₂)
      (range (torusLie P₂.torus) ∪ range T₂.e ∪ range T₂.f) ≤ (PointDerivation.map φ).range := by
    refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨l, rfl⟩ := h.bijective_comp.2 l
      exact ⟨_, h.map_torusLie l⟩
    · exact ⟨_, (h.map_rootVector _).trans (hT₂ i).symm⟩
    · obtain ⟨j, hj, hji⟩ : f (R₂.root i) ∈ R₁.root '' b₁.support := by
        rw [hR₁.image_support, ← h.image_simpleRoots h₁, ← hR₂.image_support]
        exact ⟨_, ⟨i, i.2, rfl⟩, rfl⟩
      have hline : ∀ ξ : PointDerivation k H₂,
          (∀ l : X₂ →+ k, ⁅torusLie P₂.torus l, ξ⁆ = l (-R₂.root i) • ξ) →
            ∃ a : k, a • F₂.rootVec (R₂.reflectionPerm i i) = ξ := fun ξ hξ ↦
        Submodule.mem_span_singleton.1 <| (F₂.weightSpace_root _).le <|
          mem_weightSpace_adjointComodule_iff.2 fun l ↦ by
            rw [hξ, root_reflectionPerm, reflection_apply_self]
      obtain ⟨a, ha⟩ := hline _ <| h.lie_torusLie_map (ξ := T₁.f ⟨j, hj⟩) fun l ↦ by
        rw [T₁.lie_torus_f, hji, map_neg, map_neg]
      obtain ⟨c, hc⟩ := hline (T₂.f i) fun l ↦ by rw [T₂.lie_torus_f, map_neg]
      have ha0 : a ≠ 0 := fun h0 ↦ (h.map_ne_zero (corootMap_ne_zero R₁ j)
        ((T₁.lie_e_f ⟨j, hj⟩ ⟨j, hj⟩).trans (if_pos rfl))).2 (by rw [← ha, h0, zero_smul])
      refine ⟨(c * a⁻¹) • T₁.f ⟨j, hj⟩, (map_smul _ _ _).trans ?_⟩
      change (c * a⁻¹) • PointDerivation.map φ (T₁.f ⟨j, hj⟩) = _
      rw [← ha, smul_smul, inv_mul_cancel_right₀ ha0, hc]
  exact key (T₂.lieSpan_eq_top ▸ LieSubalgebra.mem_top η)

omit [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The differential on the weight spaces. -/
theorem map_mem_weightSpace [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    (h : IsIsogeny P₁ P₂ φ f) {α : X₂} {ξ : PointDerivation k H₁} (hξ : ξ ∈ P₁.weightSpace (f α)) :
    PointDerivation.map φ ξ ∈ P₂.weightSpace α :=
  P₂.mem_weightSpace_iff_forall_lie.2 <| h.lie_torusLie_map <|
    P₁.mem_weightSpace_iff_forall_lie.1 hξ

omit [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- An isogeny matches the coroots. -/
theorem isCoroot_comp [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    (h : IsIsogeny P₁ P₂ φ f) {α : X₂} (hα : α ∈ P₂.roots) {c : X₁ →+ ℤ}
    (hc : P₁.IsCoroot (f α) c) : P₂.IsCoroot α (c.comp f) := by
  refine ⟨hα, hc.2.1, ?_⟩
  have key : P₂.cocharacterDerivation (c.comp f) =
      PointDerivation.map φ (P₁.cocharacterDerivation c) := by
    rw [P₁.cocharacterDerivation_eq_torusLie, P₂.cocharacterDerivation_eq_torusLie,
      torusLieHom_apply, torusLieHom_apply, h.map_torusLie, AddMonoidHom.comp_assoc]
  rw [key]
  refine Submodule.span_induction (p := fun ξ _ ↦ PointDerivation.map φ ξ ∈ Submodule.span k
    (Set.image2 (fun x y : PointDerivation k H₂ ↦ ⁅x, y⁆) (P₂.weightSpace α)
      (P₂.weightSpace (-α)))) ?_ ?_ ?_ ?_ hc.2.2
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [LieHom.map_lie]
    exact Submodule.subset_span ⟨_, h.map_mem_weightSpace hx, _,
      h.map_mem_weightSpace (by rwa [map_neg]), rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- An isogeny matches the roots. -/
theorem mem_roots_iff (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    {α : X₂} : f α ∈ P₁.roots ↔ α ∈ P₂.roots := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  refine and_congr (map_ne_zero_iff f h.injective) (not_congr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩)
  · refine (Submodule.eq_bot_iff _).2 fun η hη ↦ ?_
    obtain ⟨ξ, rfl⟩ := (h.bijective_map h₁ h₂).2 η
    suffices hξ : ξ ∈ P₁.weightSpace (f α) by
      rw [(Submodule.eq_bot_iff _).1 h0 ξ hξ, map_zero]
    refine P₁.mem_weightSpace_iff_forall_lie.2 fun l ↦ (h.bijective_map h₁ h₂).1 ?_
    rw [LieHom.map_lie, h.map_torusLie, map_smul]
    exact P₂.mem_weightSpace_iff_forall_lie.1 hη (l.comp f)
  · exact (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ (h.bijective_map h₁ h₂).1 <|
      ((Submodule.eq_bot_iff _).1 h0 _ (h.map_mem_weightSpace hξ)).trans (map_zero _).symm

/-- An isogeny matches the positive roots. -/
theorem image_positiveRoots (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) : f '' P₂.positiveRoots = P₁.positiveRoots := by
  refine subset_antisymm (image_subset_iff.2 (positiveRoots_subset_of_add h₂ P₂ (fun α hα ↦ ?_)
    fun α hα β hβ hαβ ↦ ?_)) (positiveRoots_subset_of_add h₁ P₁ ?_ ?_)
  · exact P₁.simpleRoots_subset (h.image_simpleRoots h₁ ▸ mem_image_of_mem f hα)
  · rw [mem_preimage, map_add]
    exact add_mem_positiveRoots h₁ P₁ hα
      (P₁.simpleRoots_subset (h.image_simpleRoots h₁ ▸ mem_image_of_mem f hβ))
      (map_add f α β ▸ (h.mem_roots_iff h₁ h₂).2 hαβ)
  · rw [← h.image_simpleRoots h₁]
    exact image_mono P₂.simpleRoots_subset
  · rw [← h.image_simpleRoots h₁]
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hαβ
    rw [← map_add] at hαβ ⊢
    exact mem_image_of_mem f (add_mem_positiveRoots h₂ P₂ hα (P₂.simpleRoots_subset hβ)
      ((h.mem_roots_iff h₁ h₂).1 hαβ))

end IsIsogeny

end MainEquivalence
