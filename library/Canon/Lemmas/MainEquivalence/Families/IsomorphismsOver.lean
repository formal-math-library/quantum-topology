import Canon.Lemmas.InfinityCat.FamilyTransportUnique

/-!
# Isomorphisms of functors over an object

Isomorphisms of functors whose components lie over the identity of one object compose, have
inverses, and extend along equivalences.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_trans_over`
* `SatakeTheory.MainEquivalence.exists_iso_symm_over`
* `SatakeTheory.MainEquivalence.exists_iso_of_precomp`
-/

universe u

open CategoryTheory InfinityCat

namespace SatakeTheory.MainEquivalence

variable {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟] {P : 𝒞 ⥤ 𝒟}
  {d : 𝒟}

/-- Isomorphisms of objects in one position lie over the identity. -/
theorem isHomLift_one {P : 𝒞 ⥤ FinPtd.{u}} {m n : FinPtd.{u}} (hm : m = FinPtd.of 1)
    (hn : n = FinPtd.of 1) {f : m ⟶ n} {A B : 𝒞} (φ : A ≅ B) (h : P.IsHomLift f φ.hom) :
    P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) φ.hom := by
  subst hm hn
  have := IsHomLift.isIso_of_lift_isIso P f φ.hom
  exact FinPtd.eq_id_of_comp_eq_id (IsIso.hom_inv_id f) ▸ h

variable {F G H : 𝒜 ⥤ 𝒞}

/-- Isomorphisms over an object compose. -/
theorem exists_iso_trans_over (h : ∃ ν : F ≅ G, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A))
    (h' : ∃ ν : G ≅ H, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A)) :
    ∃ ν : F ≅ H, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a ≪≫ b, fun A => ?_⟩
  have := ha A
  have := hb A
  exact inferInstanceAs (P.IsHomLift (𝟙 d) (a.hom.app A ≫ b.hom.app A))

/-- Isomorphisms over an object have inverses. -/
theorem exists_iso_symm_over (h : ∃ ν : F ≅ G, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A)) :
    ∃ ν : G ≅ F, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A) :=
  have ⟨a, ha⟩ := h
  ⟨a.symm, fun A => @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (a.app A) (ha A)⟩

/-- **Isomorphisms over an object extend along equivalences.** -/
theorem exists_iso_of_precomp (T : 𝒜 ⥤ ℬ) [T.IsEquivalence] {F G : ℬ ⥤ 𝒞}
    (hF : ∀ {A B} (f : A ⟶ B), P.IsHomLift (𝟙 d) (F.map f))
    (hG : ∀ {A B} (f : A ⟶ B), P.IsHomLift (𝟙 d) (G.map f))
    (h : ∃ ν : T ⋙ F ≅ T ⋙ G, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A)) :
    ∃ ν : F ≅ G, ∀ A, P.IsHomLift (𝟙 d) (ν.hom.app A) := by
  obtain ⟨α, hα⟩ := h
  let ν : F ≅ G := ((Functor.whiskeringLeft _ _ _).obj T).preimageIso α
  have hν (A : 𝒜) : ν.hom.app (T.obj A) = α.hom.app A :=
    congrArg (fun t => t.app A) (((Functor.whiskeringLeft _ _ _).obj T).map_preimage α.hom)
  refine ⟨ν, fun B => ?_⟩
  have h₁ := hF (T.objObjPreimageIso B).inv
  have h₂ := hα (T.objPreimage B)
  have h₃ := hG (T.objObjPreimageIso B).hom
  have e : ν.hom.app B = F.map (T.objObjPreimageIso B).inv ≫ α.hom.app (T.objPreimage B) ≫
      G.map (T.objObjPreimageIso B).hom := by
    rw [← hν, ← ν.hom.naturality, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  rw [e]
  infer_instance

end SatakeTheory.MainEquivalence
