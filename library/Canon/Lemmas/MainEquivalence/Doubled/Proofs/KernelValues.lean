import Canon.Lemmas.MainEquivalence.Centre.Proofs.CentreCharacters
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedValues
import Canon.MainEquivalence.DoubledGroup

/-!
# The kernel of the isogeny of a doubled group

Let `G × G × Z ⟶ M` be the isogeny of a doubled group.  Its kernel acts on `G × G` through pairs of
central points of `G` that are inverse to each other.  So they act through inverse scalars on values
on which the centre of `G` acts by one character.

## Main results

* `SatakeTheory.MainEquivalence.exists_centrePoints`: the pairs of central points.
* `SatakeTheory.MainEquivalence.exists_inverse_scalars`: their action on values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  MonoidalCategory HopfAlgebra _root_.MainEquivalence TensorProduct AlgebraicGeometry.SchemeTorsor
open scoped MonObj

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

/-- The image of a central subgroup along a split homomorphism is central. -/
theorem AlgebraicGeometry.SchemeTorsor.IsCentralPoint.comp_of_split {B : Scheme.{u}}
    {S G G' : Over B} [GrpObj G] [GrpObj G'] {j : S ⟶ G} (hj : IsCentralPoint j) (π : G ⟶ G')
    [IsMonHom π] {i : G' ⟶ G} (h : i ≫ π = 𝟙 _) : IsCentralPoint (j ≫ π) := fun T t g => by
  have h' := congrArg (· ≫ π) (hj t (g ≫ i))
  simp only [MonObj.mul_comp, Category.assoc, h, Category.comp_id] at h'
  simpa using h'

namespace SatakeTheory.MainEquivalence

section Product

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]
  {F : Over (Spec (CommRingCat.of k))} {j : F ⟶ hopfGroup k (H ⊗[k] K)}

/-- Central points of a product are central in the first factor. -/
theorem isCentralPoint_comp_includeLeft (hj : IsCentralPoint j) :
    IsCentralPoint (j ≫ isogenyHom (FDComod.includeLeftBialgHom k H K) : F ⟶ hopfGroup k H) := by
  let g : H ⊗[k] K →ₐ[k] H := Algebra.TensorProduct.lift (AlgHom.id k H)
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k K)) fun _ _ => mul_comm _ _
  refine hj.comp_of_split _ (i := algHomEquivSpec g) ((algHomEquivSpec_comp _ _).symm.trans
    ((congrArg _ (AlgHom.ext fun a => ?_)).trans algHomEquivSpec_id))
  exact (Algebra.TensorProduct.lift_tmul (AlgHom.id k H) ((Algebra.ofId k H).comp
    (Bialgebra.counitAlgHom k K)) (fun _ _ => mul_comm _ _) a 1).trans (by simp)

/-- Central points of a product are central in the second factor. -/
theorem isCentralPoint_comp_includeRight (hj : IsCentralPoint j) :
    IsCentralPoint (j ≫ isogenyHom (FDComod.includeRightBialgHom k H K) : F ⟶ hopfGroup k K) := by
  let g : H ⊗[k] K →ₐ[k] K := Algebra.TensorProduct.lift ((Algebra.ofId k K).comp
    (Bialgebra.counitAlgHom k H)) (AlgHom.id k K) fun _ _ => mul_comm _ _
  refine hj.comp_of_split _ (i := algHomEquivSpec g) ((algHomEquivSpec_comp _ _).symm.trans
    ((congrArg _ (AlgHom.ext fun a => ?_)).trans algHomEquivSpec_id))
  exact (Algebra.TensorProduct.lift_tmul ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k H))
    (AlgHom.id k K) (fun _ _ => mul_comm _ _) 1 a).trans (by simp)

end Product

section Kernel

open CartesianMonoidalCategory in
/-- The characters of the image of a point. -/
theorem pointCharacter_comp {k A B : Type u} [Field k] [AddCommGroup A] [AddCommGroup B]
    (g : B →+ A) (χ : B)
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) :
    pointCharacter χ (z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g)) =
      pointCharacter (g χ) z := by
  refine Units.ext ?_
  obtain ⟨t, ht⟩ := algHomEquivSpec.surjective (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)
  rw [val_pointCharacter, val_pointCharacter, ← Category.assoc, ← ht, ← algHomEquivSpec_comp,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H Λ Hd H' Λ' Hd' Z : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] [CommRing H'] [HopfAlgebra k H']
  [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] [CommRing Hd'] [HopfAlgebra k Hd']
  [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} (M : DoubledGroup Z P Pd P' Pd')
  {PP : Pinning k (H ⊗[k] H) (Λ × Λ)} {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Q : Pinning k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z) ((Λ × Λ) × Z)}
  (hPP : IsProduct P P PP (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQ : IsProduct PP T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hφ : IsIsogeny Q P' M.hom M.characters)

include hPP hQ hφ

/-- **The kernel of the isogeny of a doubled group** acts on `G × G` through pairs of central points
that are inverse to each other. -/
theorem exists_centrePoints (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      hopfGroup k (AddMonoidAlgebra k (((Λ × Λ) × Z) ⧸ M.characters.range))) :
    ∃ w₁ w₂ : CentrePoints P, w₁ * w₂ = 1 ∧
      w₁ ≫ centreMap P = z ≫ (kernelInclusion Q M.characters ≫
        isogenyHom (FDComod.includeLeftBialgHom k (H ⊗[k] H) _)) ≫
          isogenyHom (FDComod.includeLeftBialgHom k H H) ∧
      w₂ ≫ centreMap P = z ≫ (kernelInclusion Q M.characters ≫
        isogenyHom (FDComod.includeLeftBialgHom k (H ⊗[k] H) _)) ≫
          isogenyHom (FDComod.includeRightBialgHom k H H) := by
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have := finiteType_addMonoidAlgebra k Z
  have hr {α : Λ} (hα : α ∈ AddSubgroup.closure P.simpleRoots) :
      ((α, 0), 0) ∈ M.characters.range ∧ ((0, α), 0) ∈ M.characters.range := by
    let S := M.characters.range
    refine (AddSubgroup.closure_le (S.comap ((AddMonoidHom.inl _ _).comp (AddMonoidHom.inl _ _)) ⊓
      S.comap ((AddMonoidHom.inl _ _).comp (AddMonoidHom.inr _ _)))).2 (fun α hα => ?_) hα
    have h (b : Λ × Λ) (hb : b ∈ PP.simpleRoots) : (b, 0) ∈ S := hφ.simpleRoots_subset
      (hQ.simpleRoots_eq.ge (.inl ⟨b, hb, rfl⟩))
    exact ⟨h _ (hPP.simpleRoots_eq.ge (.inl ⟨α, hα, rfl⟩)),
      h _ (hPP.simpleRoots_eq.ge (.inr ⟨α, hα, rfl⟩))⟩
  let g₁ : Λ ⧸ AddSubgroup.closure P.simpleRoots →+ ((Λ × Λ) × Z) ⧸ M.characters.range :=
    QuotientAddGroup.map _ _ ((AddMonoidHom.inl _ _).comp (AddMonoidHom.inl _ _))
      fun α hα => (hr hα).1
  let g₂ : Λ ⧸ AddSubgroup.closure P.simpleRoots →+ ((Λ × Λ) × Z) ⧸ M.characters.range :=
    QuotientAddGroup.map _ _ ((AddMonoidHom.inl _ _).comp (AddMonoidHom.inr _ _))
      fun α hα => (hr hα).2
  refine ⟨z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g₁),
    z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g₂), ?_, ?_, ?_⟩
  · refine eq_one_of_forall_pointCharacter fun χ => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective χ
    rw [map_mul, pointCharacter_comp, pointCharacter_comp, ← MonoidHom.mul_apply,
      ← pointCharacter_add]
    have h : g₁ x + g₂ x = 0 := by
      refine (QuotientAddGroup.mk_add _ _ _).symm.trans ((QuotientAddGroup.eq_zero_iff _).2 ?_)
      simpa using M.mem_range x
    rw [h]
    refine Units.ext ?_
    rw [val_pointCharacter, ← AddMonoidAlgebra.one_def, map_one]
    rfl
  · rw [Category.assoc]
    refine congrArg (z ≫ ·) ?_
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg _ (AlgHom.ext fun a => ?_)
    change AddMonoidAlgebra.mapDomainBialgHom k g₁ (AddMonoidAlgebra.mapDomainBialgHom k _
      (P.torus a)) = AddMonoidAlgebra.mapDomainBialgHom k _ (Q.torus ((a ⊗ₜ 1) ⊗ₜ 1))
    rw [hQ.torus_tmul, hPP.torus_tmul, map_one, map_one, map_one, map_one, mul_one, mul_one]
    simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl
  · rw [Category.assoc]
    refine congrArg (z ≫ ·) ?_
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg _ (AlgHom.ext fun a => ?_)
    change AddMonoidAlgebra.mapDomainBialgHom k g₂ (AddMonoidAlgebra.mapDomainBialgHom k _
      (P.torus a)) = AddMonoidAlgebra.mapDomainBialgHom k _ (Q.torus ((1 ⊗ₜ a) ⊗ₜ 1))
    rw [hQ.torus_tmul, hPP.torus_tmul, map_one, map_one, map_one, map_one, mul_one, one_mul]
    simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl

end Kernel

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H Λ Hd H' Λ' Hd' Z : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] [CommRing H'] [HopfAlgebra k H']
  [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] [CommRing Hd'] [HopfAlgebra k Hd']
  [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}

/-- The action of central points on crystals. -/
abbrev LanglandsDatum.pointAction (D : LanglandsDatum X P Pd) {F : Over (Spec (CommRingCat.of k))}
    [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j] (hj : IsCentralPoint j) :
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) →* CatCenter D.Crystals :=
  centralAction hj fun z => bunCentre_mem_lineStabiliser hj z D.isDetLine

variable (M : DoubledGroup Z P Pd P' Pd') {PP : Pinning k (H ⊗[k] H) (Λ × Λ)}
  {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Q : Pinning k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z) ((Λ × Λ) × Z)}
  (hPP : IsProduct P P PP (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQ : IsProduct PP T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hφ : IsIsogeny Q P' M.hom M.characters) (D : LanglandsDatum X P Pd)
  (hZ : IsCentralPoint (centreMap P)) {α : CentrePoints P →* kˣ} {N : D.Sheaves}
  (hα : ∀ (i : ℤ) (a : D.Value N i) z, (D.centreAction hZ z).app D.vacuum ≫ a = (α z : k) • a)

include hPP hQ hφ hα

/-- **The kernel of the isogeny of a doubled group** acts on values with a central character through
scalars that are inverse to each other. -/
theorem exists_inverse_scalars
    (h₁ : IsCentralPoint ((kernelInclusion Q M.characters ≫
      isogenyHom (FDComod.includeLeftBialgHom k (H ⊗[k] H) _)) ≫
        isogenyHom (FDComod.includeLeftBialgHom k H H)))
    (h₂ : IsCentralPoint ((kernelInclusion Q M.characters ≫
      isogenyHom (FDComod.includeLeftBialgHom k (H ⊗[k] H) _)) ≫
        isogenyHom (FDComod.includeRightBialgHom k H H)))
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      hopfGroup k (AddMonoidAlgebra k (((Λ × Λ) × Z) ⧸ M.characters.range))) :
    ∃ c₁ c₂ : k, c₁ * c₂ = 1 ∧
      (∀ (i : ℤ) (a : D.Value N i), (D.pointAction h₁ z).app D.vacuum ≫ a = c₁ • a) ∧
      ∀ (i : ℤ) (a : D.Value N i), (D.pointAction h₂ z).app D.vacuum ≫ a = c₂ • a := by
  obtain ⟨w₁, w₂, hw, e₁, e₂⟩ := exists_centrePoints M hPP hQ hφ z
  have h {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]
      (hj : IsCentralPoint j) {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {w : CentrePoints P}
      (e : w ≫ centreMap P = z ≫ j) : D.pointAction hj z = D.centreAction hZ w :=
    congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_of_comp_eq hj hZ e.symm))
  refine ⟨α w₁, α w₂, ?_, fun i a => ?_, fun i a => ?_⟩
  · rw [← Units.val_mul, ← map_mul, hw, map_one, Units.val_one]
  · rw [← hα, h h₁ e₁]
  · rw [← hα, h h₂ e₂]

end Values

end SatakeTheory.MainEquivalence

end
