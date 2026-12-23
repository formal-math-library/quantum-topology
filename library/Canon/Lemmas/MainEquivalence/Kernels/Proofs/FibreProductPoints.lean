import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts

/-!
# Fibre products with maps that reach points smooth locally

Let a map `g : B ⟶ C` of prestacks in groupoids be fully faithful, or reach points smooth locally.
Then so does the projection from its fibre product with a map `f : A ⟶ C` to `A`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.bijective_fiberProductFst_map`: maps of points.
* `SatakeTheory.MainEquivalence.exists_fiberProductFst_hom`: the points that are reached.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}

/-- Maps out of an image come from maps of points, up to an isomorphism over the identity. -/
theorem exists_hom_comp_eq (f : A.toBasedCategory ⥤ᵇ C.toBasedCategory) (a : A.obj) {y : C.obj}
    (m : f.obj a ⟶ y) : ∃ (a' : A.obj) (v : a ⟶ a') (θ : f.obj a' ⟶ y),
      A.p.IsHomLift (eqToHom (f.w_obj a).symm ≫ C.p.map m) v ∧ C.p.IsHomLift (𝟙 (C.p.obj y)) θ ∧
        IsIso θ := by
  obtain ⟨a', v, hv⟩ := A.exists_lift a (eqToHom (f.w_obj a).symm ≫ C.p.map m)
  have hv' := hv
  rw [IsHomLift.lift_eqToHom_comp_iff] at hv'
  have := (f.isHomLift_iff (C.p.map m) v).2 hv'
  have := C.isStronglyCocartesian_of_isHomLift (C.p.map m) (f.map v)
  let θ := Functor.IsCocartesian.map C.p (C.p.map m) (f.map v) m
  have := C.isStronglyCocartesian_of_isHomLift (𝟙 (C.p.obj y)) θ
  exact ⟨a', v, θ, hv, inferInstance,
    Functor.IsStronglyCocartesian.isIso_of_base_isIso C.p (𝟙 (C.p.obj y)) θ⟩

variable (f : A.toBasedCategory ⥤ᵇ C.toBasedCategory) (g : B.toBasedCategory ⥤ᵇ C.toBasedCategory)

/-- The projection of a fibre product is fully faithful where the other map is. -/
theorem bijective_fiberProductFst_map (e e' : (fiberProduct f g).obj) (hg : Function.Bijective
    (g.map : (e.snd ⟶ e'.snd) → (g.obj e.snd ⟶ g.obj e'.snd))) : Function.Bijective
      ((fiberProductFst f g).map : (e ⟶ e') → (e.fst ⟶ e'.fst)) := by
  refine ⟨fun m m' h => FiberProductPoint.Hom.ext h (hg.1 ?_), fun m => ?_⟩
  · rw [← cancel_epi e.iso.hom, ← m.w, ← m'.w]
    exact congrArg (fun m => f.map m ≫ e'.iso.hom) h
  · obtain ⟨n, hn⟩ := hg.2 (e.iso.inv ≫ f.map m ≫ e'.iso.hom)
    exact ⟨⟨m, n, ((congrArg (e.iso.hom ≫ ·) hn).trans (e.iso.hom_inv_id_assoc _)).symm⟩, rfl⟩

/-- The projection of a fibre product reaches points smooth locally if the other map reaches their
images. -/
theorem exists_fiberProductFst_hom (a : A.obj)
    (h : ∀ p : PrimeSpectrum (C.p.obj (f.obj a)), ∃ (y : C.obj) (m : f.obj a ⟶ y),
      (∃ z, Nonempty (g.obj z ⟶ y)) ∧ (C.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (C.p.map m).hom.toRingHom))
    (p : PrimeSpectrum (A.p.obj a)) : ∃ (y : A.obj) (m : a ⟶ y),
      (∃ e, Nonempty ((fiberProductFst f g).obj e ⟶ y)) ∧ (A.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (A.p.map m).hom.toRingHom) := by
  let i : C.p.obj (f.obj a) ≅ A.p.obj a := eqToIso (f.w_obj a)
  obtain ⟨y, m, ⟨z, ⟨n⟩⟩, hm, q, hq⟩ := h (PrimeSpectrum.comap i.hom.hom.toRingHom p)
  obtain ⟨a', v, θ, hv, hθ, _⟩ := exists_hom_comp_eq f a m
  obtain ⟨z', -, τ, -, hτ, _⟩ := exists_hom_comp_eq g z n
  have ha : A.p.obj a' = C.p.obj y :=
    IsHomLift.codomain_eq A.p (eqToHom (f.w_obj a).symm ≫ C.p.map m) v
  let e : (fiberProduct f g).obj := ⟨a', z', asIso θ ≪≫ (asIso τ).symm, ha ▸ inferInstanceAs
    (C.p.IsHomLift (𝟙 (C.p.obj y)) (θ ≫ inv τ))⟩
  let j : C.p.obj y ≅ A.p.obj a' := eqToIso ha.symm
  have e₁ : A.p.map v = i.inv ≫ C.p.map m ≫ j.hom := by
    have := IsHomLift.fac' A.p (eqToHom (f.w_obj a).symm ≫ C.p.map m) v
    simpa [i, j] using this
  refine ⟨a', v, ⟨e, ⟨𝟙 _⟩⟩, ?_, PrimeSpectrum.comap j.inv.hom.toRingHom q, ?_⟩
  · rw [e₁]
    exact (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso i.symm).bijective).comp
      (hm.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso j).bijective))
  · have e₂ : A.p.map v ≫ j.inv = i.inv ≫ C.p.map m := by simp [e₁]
    have e₃ : PrimeSpectrum.comap (A.p.map v ≫ j.inv).hom.toRingHom q =
        PrimeSpectrum.comap (i.inv ≫ i.hom).hom.toRingHom p := by
      rw [e₂]
      exact congrArg (PrimeSpectrum.comap i.inv.hom.toRingHom) hq
    exact e₃.trans (by rw [i.inv_hom_id]; rfl)

end SatakeTheory.MainEquivalence

end
