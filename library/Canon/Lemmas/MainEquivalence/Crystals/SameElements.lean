import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Canon.Lemmas.MainEquivalence.Crystals.ExteriorModules
import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements

/-!
# Modules over the operators of isomorphic algebras

Modules over the differential operators of isomorphic algebras may have the same elements. So
exterior products of functors with values in such modules are those for isomorphic algebras.

## Main definitions

* `DerivedGeometry.HasSameElements`: functors whose values have the same elements.
* `DerivedGeometry.changeOperators`: modules over the operators of an isomorphic algebra.

## Main results

* `DerivedGeometry.HasSameElements.inverseImage`: inverse images along an isomorphism.
* `DerivedGeometry.IsExteriorProduct.of_hasSameElements`: exterior products.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct ModuleCat

namespace DerivedGeometry

variable {k R S D R' S' D' : Type u} [Field k] [CommRing R] [CommRing S] [CommRing D] [Algebra k R]
  [Algebra k S] [Algebra k D] [CommRing R'] [CommRing S'] [CommRing D'] [Algebra k R']
  [Algebra k S'] [Algebra k D'] {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]

/-- The values of two functors with values in modules over the operators of isomorphic algebras
have the same elements. -/
def HasSameElements (g : R ≃ₐ[k] R') (U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R))
    (U' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R')) : Prop :=
  ∃ u : ∀ X, U.obj X ≃+ U'.obj X,
    (∀ ⦃X Y⦄ (f : X ⟶ Y) x, (U'.map f).hom (u X x) = u Y ((U.map f).hom x)) ∧
      ∀ X P x, u X (P • x) = differentialOperatorsEquiv g P • u X x

/-- Modules over the operators of an isomorphic algebra. -/
def changeOperators (g : R ≃ₐ[k] R') : ModuleCat.{u} (differentialOperators k R') ⥤
    ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.restrictScalars (differentialOperatorsEquiv g).toRingEquiv.toRingHom

namespace HasSameElements

variable {g : R ≃ₐ[k] R'} {U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)}
  {U' U'' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R')}

/-- Functors with the same elements are isomorphic. -/
theorem nonempty_iso (h : HasSameElements g U U') (h' : HasSameElements g U U'') :
    Nonempty (U' ≅ U'') := by
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨v, h3, h4⟩ := h'
  refine ⟨NatIso.ofComponents (fun X => (AddEquiv.toLinearEquiv ((u X).symm.trans (v X))
    fun P x => ?_).toModuleIso) fun {X Y} f => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · obtain ⟨P, rfl⟩ := (differentialOperatorsEquiv g).surjective P
    obtain ⟨x, rfl⟩ := (u X).surjective x
    rw [← h2]
    simp [h4]
  · obtain ⟨x, rfl⟩ := (u X).surjective x
    change v Y ((u Y).symm ((U'.map f).hom (u X x))) = (U''.map f).hom (v X ((u X).symm (u X x)))
    rw [h1, h3, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- Composites with a functor of the variable. -/
theorem comp (h : HasSameElements g U U') (F : ℬ ⥤ 𝒜) : HasSameElements g (F ⋙ U) (F ⋙ U') := by
  obtain ⟨u, h1, h2⟩ := h
  exact ⟨fun X => u (F.obj X), fun X Y f => h1 (F.map f), fun X => h2 (F.obj X)⟩

/-- Isomorphic functors. -/
theorem of_iso (h : HasSameElements g U U') {V : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)}
    {V' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R')} (i : U ≅ V) (j : U' ≅ V') :
    HasSameElements g V V' := by
  obtain ⟨u, h1, h2⟩ := h
  refine ⟨fun X => ((i.app X).toLinearEquiv.symm.toAddEquiv.trans (u X)).trans
    (j.app X).toLinearEquiv.toAddEquiv, fun X Y f x => ?_, fun X P x => ?_⟩
  · change (V'.map f).hom ((j.hom.app X).hom (u X ((i.inv.app X).hom x))) =
      (j.hom.app Y).hom (u Y ((i.inv.app Y).hom ((V.map f).hom x)))
    have h3 := ConcreteCategory.congr_hom (j.hom.naturality f) (u X ((i.inv.app X).hom x))
    have h4 := ConcreteCategory.congr_hom (i.inv.naturality f) x
    exact h3.symm.trans (congrArg (j.hom.app Y).hom ((h1 f _).trans (congrArg (u Y) h4.symm)))
  · change (j.hom.app X).hom (u X ((i.inv.app X).hom (P • x))) =
      differentialOperatorsEquiv g P • (j.hom.app X).hom (u X ((i.inv.app X).hom x))
    rw [map_smul, h2, map_smul]

/-- Change of operators along the isomorphism. -/
theorem changeOperators (U' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R')) :
    HasSameElements g (U' ⋙ DerivedGeometry.changeOperators g) U' :=
  ⟨fun _ => AddEquiv.refl _, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

open SmoothCrystals in
attribute [local instance] functionsModule in
/-- Inverse images along the isomorphism. -/
theorem inverseImage [Algebra.Smooth k R] [Algebra R R'] [IsScalarTower k R R']
    (hg : ∀ r, g r = algebraMap R R' r) (U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)) :
    HasSameElements g U (U ⋙ SmoothCrystals.inverseImage k R R') := by
  have h (M : ModuleCat.{u} (differentialOperators k R)) :
      Function.Bijective (inverseImageUnit R' M) := by
    have hb : Function.Bijective (Algebra.linearMap R R') := by
      have h : ⇑(Algebra.linearMap R R') = g := funext fun r => (hg r).symm
      exact h ▸ g.bijective
    let e := (TensorProduct.lid R M).symm.trans
      (LinearEquiv.rTensor M (LinearEquiv.ofBijective (Algebra.linearMap R R') hb))
    have he (x : M) : e x = inverseImageUnit R' M x :=
      congrArg (· ⊗ₜ[R] x) (map_one (algebraMap R R'))
    exact (funext he : ⇑e = _) ▸ e.bijective
  refine ⟨fun X => AddEquiv.ofBijective _ (h (U.obj X)), fun _ _ _ _ => rfl, fun X P x => ?_⟩
  · exact (smul_inverseImageUnit (U.obj X) (fun r => by
      rw [← hg, ← hg, differentialOperatorsEquiv_apply, AlgEquiv.symm_apply_apply]) x).symm

end HasSameElements

namespace IsExteriorProduct

variable {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D} {φ' : R' →ₐ[k] D'} {ψ' : S' →ₐ[k] D'} {gR : R ≃ₐ[k] R'}
  {gS : S ≃ₐ[k] S'} {gD : D ≃ₐ[k] D'} {U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)}
  {V : ℬ ⥤ ModuleCat.{u} (differentialOperators k S)}
  {T : 𝒜 × ℬ ⥤ ModuleCat.{u} (differentialOperators k D)}
  {U' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R')}
  {V' : ℬ ⥤ ModuleCat.{u} (differentialOperators k S')}
  {T' : 𝒜 × ℬ ⥤ ModuleCat.{u} (differentialOperators k D')}

/-- **Isomorphic algebras.** -/
theorem of_hasSameElements (h : IsExteriorProduct φ ψ U V T) (hφ : ∀ r, φ' (gR r) = gD (φ r))
    (hψ : ∀ s, ψ' (gS s) = gD (ψ s)) (hU : HasSameElements gR U U') (hV : HasSameElements gS V V')
    (hT : HasSameElements gD T T') : IsExteriorProduct φ' ψ' U' V' T' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨u, u1, u2⟩ := hU
  obtain ⟨v, v1, v2⟩ := hV
  obtain ⟨t, t1, t2⟩ := hT
  have hE (X : 𝒜 × ℬ) : ∃ E : U'.obj X.1 ⊗[k] V'.obj X.2 ≃+ T'.obj X,
      ∀ x y, E (u X.1 x ⊗ₜ v X.2 y) = t X (e X (x ⊗ₜ y)) := by
    let u' : U.obj X.1 ≃ₗ[k] U'.obj X.1 := (u X.1).toLinearEquiv fun r x => (u2 X.1 _ x).trans
      (congrArg (· • u X.1 x) ((differentialOperatorsEquiv gR).commutes r))
    let v' : V.obj X.2 ≃ₗ[k] V'.obj X.2 := (v X.2).toLinearEquiv fun r x => (v2 X.2 _ x).trans
      (congrArg (· • v X.2 x) ((differentialOperatorsEquiv gS).commutes r))
    refine ⟨((TensorProduct.congr u' v').symm.toAddEquiv.trans (e X)).trans (t X), fun x y => ?_⟩
    exact congrArg (fun z => t X (e X z)) ((TensorProduct.congr u' v').symm_apply_apply (x ⊗ₜ y))
  choose E hE using hE
  refine ⟨E, fun X Y f x y => ?_, fun X P Q L h x y => ?_⟩
  · obtain ⟨x, rfl⟩ := (u X.1).surjective x
    obtain ⟨y, rfl⟩ := (v X.2).surjective y
    rw [hE, t1, h1, u1, v1, hE]
  · obtain ⟨x, rfl⟩ := (u X.1).surjective x
    obtain ⟨y, rfl⟩ := (v X.2).surjective y
    obtain ⟨P, rfl⟩ := (differentialOperatorsEquiv gR).surjective P
    obtain ⟨Q, rfl⟩ := (differentialOperatorsEquiv gS).surjective Q
    obtain ⟨L, rfl⟩ := (differentialOperatorsEquiv gD).surjective L
    have h3 := h2 X P Q L (fun r s => gD.injective (by
      have := h (gR r) (gS s)
      simpa [differentialOperatorsEquiv_apply, hφ, hψ, ← map_mul] using this)) x y
    rw [hE, ← t2, h3, ← hE, u2, v2]

end IsExteriorProduct

end DerivedGeometry

end
