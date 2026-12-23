import Canon.Lemmas.CategoryTheory.Triangulated.CoefficientsAbove
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves

/-!
# Base change of the values of a functor at affine families

Let `e` be an exact functor on the sheaves on a prestack that preserves coproducts.  If its values
at an affine family over `R` are flat over `R`, then the values at its base change to an algebra
`R'` over `R` are their tensor products with `R'`.  This is also true if `R'` is flat over `R` and
there are no values in high degrees.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.exists_linearEquiv`
* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.exists_linearEquiv_of_flat_algebra`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Limits Opposite DerivedGeometry InfinityCat SSet
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack TensorProduct Triangulated

namespace SatakeTheory.MainEquivalence

section Adjoints

variable {A B B' : Type*} [Category* A] [Category* B] [Category* B'] {L : A ⥤ B} {T : B ⥤ A}
  (adj : L ⊣ T) {G : B ⥤ B'} {p : B' ⥤ B} (P : G ⊣ p) {L' : A ⥤ B'} {T' : B' ⥤ A} (adj' : L' ⊣ T')
  (α : L ⋙ G ≅ L') {a : A} {o : B} {o' : B'} (i : L.obj a ≅ o) (j : G.obj o ≅ o')
  (i' : L'.obj a ≅ o')

include α in
/-- Right adjoints of composites are composites, and take the unit to the unit up to an
automorphism. -/
theorem exists_comp_push_iso : ∃ (ρ : p ⋙ T ≅ T') (u : o' ≅ o'),
    adj.homEquiv _ _ i.hom ≫ T.map (P.homEquiv _ _ j.hom) ≫ ρ.hom.app o' =
      adj'.homEquiv _ _ i'.hom ≫ T'.map u.hom := by
  let κ := (adj.comp P).ofNatIsoLeft α
  refine ⟨κ.rightAdjointUniq adj', i'.symm ≪≫ α.symm.app a ≪≫ G.mapIso i ≪≫ j, ?_⟩
  have h₁ (f : L'.obj a ⟶ o') :
      κ.homEquiv _ _ f ≫ (κ.rightAdjointUniq adj').hom.app o' = adj'.homEquiv _ _ f := by
    rw [κ.homEquiv_unit, adj'.homEquiv_unit, Category.assoc,
      (κ.rightAdjointUniq adj').hom.naturality, κ.unit_rightAdjointUniq_hom_app_assoc adj']
  have h₂ : adj.homEquiv _ _ i.hom ≫ T.map (P.homEquiv _ _ j.hom) =
      κ.homEquiv _ _ (α.inv.app a ≫ G.map i.hom ≫ j.hom) := by
    rw [← adj.homEquiv_naturality_right, ← P.homEquiv_naturality_left]
    refine Eq.trans ?_ (Adjunction.homEquiv_ofNatIsoLeft_apply (adj.comp P) α _).symm
    rw [α.hom_inv_id_app_assoc, Adjunction.comp_homEquiv]
    rfl
  rw [← Category.assoc, h₂, h₁, ← adj'.homEquiv_naturality_right]
  simp

end Adjoints

variable {k : Type u} [Field k] [CharZero k]

namespace AffineFamily

variable {Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] {F : AffineFamily Y R}
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D) [e.Additive]
  [HasZeroObject D] [Pretriangulated D] [e.CommShift ℤ] [e.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) e]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F.push]
  (hy : CompactThick.factorsFiniteSums.{u} D (e.obj (unitObject Y)))

omit [∀ J : Type u, PreservesColimitsOfShape (Discrete J) e]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F.push] [HasZeroObject D]
  [Pretriangulated D] [e.CommShift ℤ] [e.IsTriangulated] in
/-- Base change of the values of some degrees, if they determine the values of these degrees at the
module `R'`. -/
theorem IsBaseChange.exists_linearEquiv_of_bijective {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra R R'] {F' : AffineFamily Y R'} (h : F.IsBaseChange F') [F.push.Additive] {S : ℤ → Prop}
    (h0 : S 0) (hS : ∀ i, S i → ∀ M : StableHomotopy (isStableCategory_qcoh F.base),
      (∀ j : ℤ, j ≠ 0 → Subsingleton (unitObject F.base ⟶ M⟦j⟧)) →
        (R' ≃ₗ[R] MapsFrom F.functions.toRingEquiv.toRingHom M) → Function.Bijective
          (valueMap (F.push ⋙ e) (σ := F.functions.toRingEquiv.toRingHom) (V := F.Value e)
            (val := fun i => AddMonoidHom.id (F.Value e i)) (fun _ _ _ => rfl) i M)) :
    ∃ (θ : ∀ i, S i → R' ⊗[R] F.Value e i ≃ₗ[R'] F'.Value e i) (u : R'ˣ),
      θ 0 h0 (1 ⊗ₜ F.one e) = u • F'.one e := by
  obtain ⟨g, ⟨α⟩, hg⟩ := h
  have hO' := (factorsFiniteSums_unitObject F'.isStronglyInitial_point F'.proj_point).1
  have := isLeftAdjoint_hoPull F.isStronglyInitial_point F.proj_point g
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F.base)
    (hD := isStableCategory_qcoh F'.base) (preservesSmallColimits_underlyingPullback_field g)
  have := F'.adj.right_adjoint_additive
  let P := Adjunction.ofIsLeftAdjoint (hoPull g)
  have := P.right_adjoint_additive
  let i := eqToIso (hoPull_obj_unitObject F.map)
  let i' := eqToIso (hoPull_obj_unitObject F'.map)
  let j := eqToIso (hoPull_obj_unitObject g)
  obtain ⟨ρ, w, hρ⟩ := exists_comp_push_iso F.adj P F'.adj α i j i'
  have hj (r : R) : (hoPull g).map (F.functions r) ≫ j.hom =
      j.hom ≫ F'.functions (algebraMap R R' r) :=
    eq_of_heq ((CategoryTheory.comp_eqToHom_heq _ (hoPull_obj_unitObject g)).trans
      ((hg r).trans (eqToHom_comp_heq _ (hoPull_obj_unitObject g)).symm))
  obtain ⟨β, -⟩ := exists_linearEquiv_mapsFrom P j (σ := F.functions.toRingEquiv.toRingHom)
    (σ' := F'.functions.toRingEquiv.toRingHom) F'.functions.bijective hj
  choose θ hθ using fun i hi => exists_baseChange_linearEquiv (F.push ⋙ e)
    (σ := F.functions.toRingEquiv.toRingHom) (V := F.Value e)
    (val := fun i => AddMonoidHom.id (F.Value e i)) (fun i r a => rfl) P j
    (σ' := F'.functions.toRingEquiv.toRingHom) F'.functions.bijective hj
    (Functor.isoWhiskerRight ρ e) (V' := F'.Value e i)
    (val' := AddMonoidHom.id (F'.Value e i)) (fun r a => rfl) Function.bijective_id
    (hS i hi _ (fun n hn => subsingleton_hom_rightAdjoint P j
      (subsingleton_unitObject_shift F'.isStronglyInitial_point F'.proj_point hn)) β)
  let u : (End (unitObject F'.base))ˣ := ⟨w.hom, w.inv, w.inv_hom_id, w.hom_inv_id⟩
  refine ⟨θ, Units.map F'.functions.symm.toMonoidHom u, (hθ 0 h0 (F.one e)).trans ?_⟩
  have hz {M N : StableHomotopy (isStableCategory_qcoh Y)} (a : unitObject Y ⟶ M) (b : M ⟶ N) :
      (e.map a ≫ (shiftFunctorZero D ℤ).inv.app _) ≫ (e.map b)⟦(0 : ℤ)⟧' =
        e.map (a ≫ b) ≫ (shiftFunctorZero D ℤ).inv.app _ := by
    rw [Category.assoc, e.map_comp, Category.assoc]
    exact congrArg (e.map a ≫ ·) ((shiftFunctorZero D ℤ).inv.naturality (e.map b)).symm
  have hu : F'.functions (F'.functions.symm w.hom) = w.hom := F'.functions.apply_symm_apply _
  have h₁ := hz (F.adj.homEquiv _ _ i.hom)
    (F.push.map (P.homEquiv _ _ j.hom) ≫ ρ.hom.app (unitObject F'.base))
  have h₂ := hz (F'.adj.homEquiv _ _ i'.hom) (F'.push.map w.hom)
  rw [hρ, ← h₂, e.map_comp] at h₁
  refine h₁.trans ?_
  rw [← hu]
  rfl

include hy

/-- **Base change of the values.** -/
theorem IsBaseChange.exists_linearEquiv {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R']
    {F' : AffineFamily Y R'} (h : F.IsBaseChange F') (hF : ∀ i, Module.Flat R (F.Value e i)) :
    ∃ (θ : ∀ i, R' ⊗[R] F.Value e i ≃ₗ[R'] F'.Value e i) (u : R'ˣ),
      θ 0 (1 ⊗ₜ F.one e) = u • F'.one e := by
  have hO := factorsFiniteSums_unitObject F.isStronglyInitial_point F.proj_point
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh F.base) (isCocomplete_qcoh F.base)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F.base) (preservesSmallColimits_underlyingPullback_field F.map)
  let := F.adj.rightAdjointCommShift ℤ
  have := F.adj.commShift_of_leftAdjoint ℤ
  have := F.adj.isTriangulated_rightAdjoint
  have := F.adj.right_adjoint_additive
  obtain ⟨θ, u, hθ⟩ := h.exists_linearEquiv_of_bijective e (S := fun _ => True) trivial
    fun i _ M hM _ => bijective_valueMap (F.push ⋙ e) (fun _ _ _ => rfl) hO.2
      (prop_of_unitObject F.isStronglyInitial_point F.proj_point) F.functions.bijective
      (fun i => subsingleton_unitObject_shift F.isStronglyInitial_point F.proj_point) hy
      (fun i => Function.bijective_id) hM i
  exact ⟨fun i => θ i trivial, u, hθ⟩

/-- **Flat base change of the values.** -/
theorem IsBaseChange.exists_linearEquiv_of_flat_algebra {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra R R'] [Module.Flat R R'] {F' : AffineFamily Y R'} (h : F.IsBaseChange F') {m : ℤ}
    (hm : ∀ M : StableHomotopy (isStableCategory_qcoh F.base),
      (∀ i : ℤ, i ≠ 0 → Subsingleton (unitObject F.base ⟶ M⟦i⟧)) →
        ∀ i > m, Subsingleton (e.obj (unitObject Y) ⟶ (e.obj (F.push.obj M))⟦i⟧)) :
    ∃ (θ : ∀ i, R' ⊗[R] F.Value e i ≃ₗ[R'] F'.Value e i) (u : R'ˣ),
      θ 0 (1 ⊗ₜ F.one e) = u • F'.one e := by
  obtain ⟨_, hO⟩ := factorsFiniteSums_unitObject F.isStronglyInitial_point F.proj_point
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh F.base) (isCocomplete_qcoh F.base)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F.base) (preservesSmallColimits_underlyingPullback_field F.map)
  let := F.adj.rightAdjointCommShift ℤ
  have := F.adj.commShift_of_leftAdjoint ℤ
  have := F.adj.isTriangulated_rightAdjoint
  have := F.adj.right_adjoint_additive
  obtain ⟨θ, u, hθ⟩ := h.exists_linearEquiv_of_bijective e (S := fun _ => True) trivial
    fun i _ M hM β =>
      have := Module.Flat.of_linearEquiv β.symm
      bijective_valueMap_of_flat_mapsFrom hO
        (fun i => subsingleton_unitObject_shift F.isStronglyInitial_point F.proj_point)
        F.functions.bijective (fun i => Function.bijective_id) hy hm hM i
  exact ⟨fun i => θ i trivial, u, hθ⟩

end AffineFamily

end SatakeTheory.MainEquivalence
