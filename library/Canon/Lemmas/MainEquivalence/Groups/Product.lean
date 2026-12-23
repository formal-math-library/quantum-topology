import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.MainEquivalence.Groups.Frame
import Canon.Lemmas.MainEquivalence.Groups.Isogeny
import Canon.Lemmas.MainEquivalence.Groups.ProductBorel
import Canon.Lemmas.SatakeTheory.Unique.Values.ConnectedPowers
import Canon.MainEquivalence.Product

/-!
# Products of pinned reductive groups

The product of two connected reductive groups is connected and reductive, two pinnings give one of
the product, and the based root datum of the product is the sum of the two based root data.

## Main results

* `MainEquivalence.isReductive_tensorProduct`: the product is reductive.
* `MainEquivalence.exists_isProduct`: its pinning.
* `MainEquivalence.IsProduct.hasBasedRootDatum`: its based root datum.
* `MainEquivalence.IsProduct.isDual`: the dual group of a product.
-/

noncomputable section

open Coalgebra HopfAlgebra RootPairing Set TensorProduct

universe u v

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {j₁ : X₁ →+ X}
  {j₂ : X₂ →+ X}

section Roots

variable [Algebra.FiniteType k (H₁ ⊗[k] H₂)] {T : BorelTorus k (H₁ ⊗[k] H₂) X}
  (hT : ∀ a b, T.torus (a ⊗ₜ b) = AddMonoidAlgebra.mapDomainBialgHom k j₁ (P₁.torus a) *
    AddMonoidAlgebra.mapDomainBialgHom k j₂ (P₂.torus b))

omit [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]

include hT

/-- The root vectors of the first factor. -/
theorem lieLeft_mem_weightSpace [Algebra.FiniteType k H₁] {x : X₁} {ξ : PointDerivation k H₁}
    (hξ : ξ ∈ P₁.weightSpace x) : lieLeft ξ ∈ T.weightSpace (j₁ x) :=
  T.mem_weightSpace_iff_forall_lie.2 <| lie_torusLie_lieLeft hT
    (P₁.mem_weightSpace_iff_forall_lie.1 hξ)

/-- The root vectors of the second factor. -/
theorem lieRight_mem_weightSpace [Algebra.FiniteType k H₂] {x : X₂} {ξ : PointDerivation k H₂}
    (hξ : ξ ∈ P₂.weightSpace x) : lieRight ξ ∈ T.weightSpace (j₂ x) :=
  T.mem_weightSpace_iff_forall_lie.2 <| lie_torusLie_lieRight hT
    (P₂.mem_weightSpace_iff_forall_lie.1 hξ)

end Roots

section Datum

variable {ι₁ ι₂ : Type v} [Finite ι₁] [Finite ι₂] {Y₁ Y₂ Y : Type u} [AddCommGroup Y₁]
  [AddCommGroup Y₂] [AddCommGroup Y] {R₁ : RootDatum ι₁ X₁ Y₁} {R₂ : RootDatum ι₂ X₂ Y₂}
  {b₁ : R₁.Base} {b₂ : R₂.Base} {p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {c₁ : Y₁ →+ Y} {c₂ : Y₂ →+ Y} [p.IsPerfPair]

/-- **The based root datum of a product** is the sum of the based root data. -/
theorem IsProduct.hasBasedRootDatum {P : Pinning k (H₁ ⊗[k] H₂) X} (hP : IsProduct P₁ P₂ P j₁ j₂)
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hb₁ : P₁.HasBasedRootDatum R₁ b₁)
    (hb₂ : P₂.HasBasedRootDatum R₂ b₂) (h : IsOrthogonal R₁ R₂ p j₁ j₂ c₁ c₂) :
    P.HasBasedRootDatum (sumDatum h) (sumBase h b₁ b₂) := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  obtain ⟨_, F₁, hF₁⟩ := exists_rootVectors h₁ hb₁
  obtain ⟨_, F₂, hF₂⟩ := exists_rootVectors h₂ hb₂
  refine (prodDecomposition h hP.torus_tmul hP.bijective F₁ F₂).hasBasedRootDatum ?_
  rw [borelIdeal_prod, ← hF₁, ← hF₂]
  exact hP.borel_eq

omit [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] [Finite ι₁]
  [Finite ι₂] in
/-- The simple roots of a sum of based root data. -/
theorem simpleRoots_eq_union {T : BorelTorus k (H₁ ⊗[k] H₂) X}
    {h : IsOrthogonal R₁ R₂ p j₁ j₂ c₁ c₂} (hb : T.HasBasedRootDatum (sumDatum h) (sumBase h b₁ b₂))
    (hb₁ : P₁.HasBasedRootDatum R₁ b₁) (hb₂ : P₂.HasBasedRootDatum R₂ b₂) :
    T.simpleRoots = j₁ '' P₁.simpleRoots ∪ j₂ '' P₂.simpleRoots := by
  rw [← hb.image_support, ← hb₁.image_support, ← hb₂.image_support, image_image, image_image]
  refine (congrArg ((sumDatum h).root '' ·) (coe_disjSum b₁.support b₂.support)).trans ?_
  rw [image_union, image_image, image_image]
  rfl

end Datum

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] in
/-- The pinning vector of the trivial character is zero. -/
theorem rootVector_zero (P₁ : Pinning k H₁ X₁) : P₁.rootVector 0 = 0 :=
  of_not_not fun h ↦ ((P₁.rootVector_ne_zero_iff 0).1 h).1.1 rfl

/-- **Two pinned groups have a product.** -/
theorem exists_isProduct (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (P₁ : Pinning k H₁ X₁)
    (P₂ : Pinning k H₂ X₂) {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
    (hj : Function.Bijective (j₁.coprod j₂)) :
    ∃ P : Pinning k (H₁ ⊗[k] H₂) X, IsProduct P₁ P₂ P j₁ j₂ := by
  classical
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  obtain ⟨ι₁, _, R₁, b₁, _, hb₁, -⟩ := exists_triangularFrame h₁ P₁
  obtain ⟨ι₂, _, R₂, b₂, _, hb₂, -⟩ := exists_triangularFrame h₂ P₂
  obtain ⟨-, F₁, hF₁⟩ := exists_rootVectors h₁ hb₁
  obtain ⟨-, F₂, hF₂⟩ := exists_rootVectors h₂ hb₂
  obtain ⟨c₁, c₂, h⟩ := exists_isOrthogonal hj R₁ R₂
  obtain ⟨q₁, q₂, h₁₁, h₂₁, h₁₂, h₂₂, hq⟩ := exists_projections hj
  let φ : H₁ ⊗[k] H₂ →ₐc[k] AddMonoidAlgebra k X :=
    (Bialgebra.mulBialgHom k (AddMonoidAlgebra k X)).comp
      (Bialgebra.TensorProduct.map ((AddMonoidAlgebra.mapDomainBialgHom k j₁).comp P₁.torus)
        ((AddMonoidAlgebra.mapDomainBialgHom k j₂).comp P₂.torus))
  let F := prodDecomposition (φ := φ) h (fun _ _ ↦ rfl) hj F₁ F₂
  let T := F.toBorelTorus F.minimal_isTorus_ker (sumBase h b₁ b₂)
  let v (x : X) : PointDerivation k (H₁ ⊗[k] H₂) :=
    lieLeft (if q₂ x = 0 then P₁.rootVector (q₁ x) else 0) +
      lieRight (if q₁ x = 0 then P₂.rootVector (q₂ x) else 0)
  have hx₁ {x} (hx : q₂ x = 0) : j₁ (q₁ x) = x := by simpa [hx] using hq x
  have hx₂ {x} (hx : q₁ x = 0) : j₂ (q₂ x) = x := by simpa [hx] using hq x
  have hv (x) : v x ∈ T.weightSpace x := by
    refine add_mem ?_ ?_
    · split_ifs with hx
      · exact (congrArg T.weightSpace (hx₁ hx)).le (lieLeft_mem_weightSpace (fun _ _ ↦ rfl)
          (P₁.rootVector_mem _))
      · rw [map_zero]
        exact zero_mem _
    · split_ifs with hx
      · exact (congrArg T.weightSpace (hx₂ hx)).le (lieRight_mem_weightSpace (fun _ _ ↦ rfl)
          (P₂.rootVector_mem _))
      · rw [map_zero]
        exact zero_mem _
  have hv₀ (x) : v x ≠ 0 ↔ x ∈ T.simpleRoots := by
    rw [simpleRoots_eq_union (F.hasBasedRootDatum rfl) hb₁ hb₂, Ne, lieLeft_add_lieRight_eq_zero,
      not_and_or]
    refine or_congr ?_ ?_
    · split_ifs with hx
      · refine (P₁.rootVector_ne_zero_iff _).trans ⟨fun hα ↦ ⟨_, hα, hx₁ hx⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        rwa [h₁₁]
      · refine iff_of_false (· rfl) ?_
        rintro ⟨y, -, rfl⟩
        exact hx (h₂₁ y)
    · split_ifs with hx
      · refine (P₂.rootVector_ne_zero_iff _).trans ⟨fun hα ↦ ⟨_, hα, hx₂ hx⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        rwa [h₂₂]
      · refine iff_of_false (· rfl) ?_
        rintro ⟨y, -, rfl⟩
        exact hx (h₁₂ y)
  refine ⟨⟨T, v, hv, hv₀⟩, hj, fun _ _ ↦ rfl, ?_, fun α a b ↦ ?_, fun α a b ↦ ?_⟩
  · refine (borelIdeal_prod h (fun _ _ ↦ rfl) hj F₁ F₂ b₁ b₂).trans ?_
    rw [hF₁, hF₂]
  · have hα : v (j₁ α) = lieLeft (P₁.rootVector α) := by
      simp [v, h₁₁, h₂₁, rootVector_zero]
    refine (congrArg (PointDerivation.toForm k _ · (a ⊗ₜ b)) hα).trans ?_
    rw [PointDerivation.toForm_map, leftFactor_tmul, map_smul, smul_eq_mul, mul_comm]
  · have hα : v (j₂ α) = lieRight (P₂.rootVector α) := by
      simp [v, h₁₂, h₂₂, rootVector_zero]
    refine (congrArg (PointDerivation.toForm k _ · (a ⊗ₜ b)) hα).trans ?_
    rw [PointDerivation.toForm_map, rightFactor_tmul, map_smul, smul_eq_mul]

/-- **The product of two connected reductive groups is connected and reductive.** -/
theorem isReductive_tensorProduct (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) :
    IsReductive k (H₁ ⊗[k] H₂) ∧ ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂)) := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  have := SatakeTheory.connectedSpace_tensorProduct (k := k) H₁ H₂
  obtain ⟨X₁, _, _, _, ⟨P₁⟩⟩ := h₁.exists_pinning
  obtain ⟨X₂, _, _, _, ⟨P₂⟩⟩ := h₂.exists_pinning
  obtain ⟨P, hP⟩ := exists_isProduct h₁ h₂ P₁ P₂ (j₁ := .inl X₁ X₂) (j₂ := .inr X₁ X₂) <| by
    rw [AddMonoidHom.coprod_inl_inr]
    exact Function.bijective_id
  obtain ⟨ι₁, _, R₁, b₁, _, hb₁, -⟩ := exists_triangularFrame h₁ P₁
  obtain ⟨ι₂, _, R₂, b₂, _, hb₂, -⟩ := exists_triangularFrame h₂ P₂
  obtain ⟨-, F₁, -⟩ := exists_rootVectors h₁ hb₁
  obtain ⟨-, F₂, -⟩ := exists_rootVectors h₂ hb₂
  obtain ⟨c₁, c₂, h⟩ := exists_isOrthogonal hP.bijective R₁ R₂
  exact ⟨(prodDecomposition h hP.torus_tmul hP.bijective F₁ F₂).isReductive (sumBase h b₁ b₂), this⟩

/-- **The dual group of a product is the product of the dual groups.** -/
theorem IsProduct.isDual {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁] [CommRing Hd₂]
    [HopfAlgebra k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
    (hd₂ : IsReductive k Hd₂) {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ X₁)}
    {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ X₂)} {P : Pinning k (H₁ ⊗[k] H₂) (X₁ × X₂)}
    {Pd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (X₁ × X₂))}
    (hdual₁ : P₁.IsDual Pd₁) (hdual₂ : P₂.IsDual Pd₂)
    (h : IsProduct P₁ P₂ P (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hd : IsProduct Pd₁ Pd₂ Pd (LinearMap.fst ℤ X₁ X₂).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ X₁ X₂).dualMap.toAddMonoidHom) : P.IsDual Pd := by
  obtain ⟨ι₁, _, R₁, b₁, hR₁, hb₁, hbd₁⟩ := hdual₁
  obtain ⟨ι₂, _, R₂, b₂, hR₂, hb₂, hbd₂⟩ := hdual₂
  have ho : IsOrthogonal R₁ R₂ (Module.Dual.eval ℤ (X₁ × X₂)) (AddMonoidHom.inl _ _)
      (AddMonoidHom.inr _ _) (LinearMap.fst ℤ X₁ X₂).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ X₁ X₂).dualMap.toAddMonoidHom :=
    ⟨fun x y ↦ (hR₁ x y).symm, fun x y ↦ (hR₂ x y).symm, fun x y ↦ map_zero y, fun x y ↦ map_zero y⟩
  exact ⟨ι₁ ⊕ ι₂, inferInstance, sumDatum ho, sumBase ho b₁ b₂, fun _ _ ↦ rfl,
    h.hasBasedRootDatum h₁ h₂ hb₁ hb₂ ho, hd.hasBasedRootDatum hd₁ hd₂ hbd₁ hbd₂ ho.flip⟩

end MainEquivalence
