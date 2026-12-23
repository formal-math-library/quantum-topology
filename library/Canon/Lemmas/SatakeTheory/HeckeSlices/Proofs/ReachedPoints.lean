import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Maps to points that a morphism reaches

If a morphism of prestacks reaches all points smooth locally, then smooth maps go from all points to
its values.  Over an algebraically closed field such a map has a section.

## Main results

* `SatakeTheory.HeckeSlices.exists_hom_obj_of_reached`, `SatakeTheory.HeckeSlices.exists_hom_obj_comp`:
  smooth maps to the values of a morphism.
* `SatakeTheory.HeckeSlices.nonempty_hom_of_smooth`: sections.
-/

noncomputable section

universe u

open CategoryTheory LanglandsTheory DerivedGeometry SatakeTheory.OneLabel SatakeTheory.Tori

namespace SatakeTheory.HeckeSlices

section Reached

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}

/-- Points that have a property and are reached by a morphism smooth locally map to values of the
morphism that have the property. -/
theorem exists_hom_obj_of_reached {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {S : ObjectProperty V.obj} (hS : ∀ {a b : V.obj}, (a ⟶ b) → S a → S b)
    (h : HoldsSmoothLocally S) (hF : HoldsSmoothLocally (reached F)) (z : V.obj)
    (p : PrimeSpectrum (V.p.obj z)) : ∃ (c : W.obj) (m : z ⟶ F.obj c), S (F.obj c) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom) := by
  obtain ⟨b, m, ⟨hb, c₀, ⟨n⟩⟩, hm, q, rfl⟩ := h.inf hS hF z p
  obtain ⟨c, -, θ, hθ, -⟩ := Kashiwara.CutOut.exists_hom_map_lift F n
  have : IsIso θ := BunPicard.isIso_of_isHomLift_id _ θ (R := V.p.obj b)
  refine ⟨c, m ≫ inv θ, hS (inv θ) hb, ?_, PrimeSpectrum.comap (V.p.map θ).hom.toRingHom q, ?_⟩
  · rw [V.p.map_comp]
    exact hm.comp (.of_bijective (ConcreteCategory.bijective_of_isIso (V.p.map (inv θ))))
  · refine congrArg (fun φ => PrimeSpectrum.comap (CommAlgCat.Hom.hom φ).toRingHom q)
      (?_ : V.p.map (m ≫ inv θ) ≫ V.p.map θ = _)
    rw [← V.p.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Maps that cover the spectrum smooth locally compose with values of morphisms of prestacks. -/
theorem exists_hom_obj_comp (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {z : V.obj} {c : W.obj}
    (m : z ⟶ F.obj c) (hm : (V.p.map m).hom.toRingHom.Smooth)
    (p : PrimeSpectrum (V.p.obj (F.obj c))) {Q : ObjectProperty W.obj}
    (h : ∀ p : PrimeSpectrum (W.p.obj c), ∃ (c' : W.obj) (φ : c ⟶ c'),
      (W.p.map φ).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (W.p.map φ).hom.toRingHom) ∧ Q c') :
    ∃ (c' : W.obj) (n : z ⟶ F.obj c'), (V.p.map n).hom.toRingHom.Smooth ∧
      PrimeSpectrum.comap (V.p.map m).hom.toRingHom p ∈
        Set.range (PrimeSpectrum.comap (V.p.map n).hom.toRingHom) ∧ Q c' := by
  obtain ⟨⟨C, _, q⟩, hl, hc⟩ := W
  obtain ⟨F, hF⟩ := F
  change C ⥤ V.obj at F
  change F ⋙ V.p = q at hF
  subst hF
  obtain ⟨c', φ, hφ, ⟨r, rfl⟩, hc'⟩ := h p
  refine ⟨c', m ≫ F.map φ, ?_, ⟨r, ?_⟩, hc'⟩
  · rw [V.p.map_comp]
    exact hm.comp hφ
  · rw [V.p.map_comp]
    rfl

end Reached

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]

/-- Smooth maps from an algebraically closed field to a non-zero algebra have sections. -/
theorem exists_comp_eq_id_of_smooth {A B : CommAlgCat.{u} k} (hA : A = .of k K) (f : A ⟶ B)
    (hf : f.hom.toRingHom.Smooth) [Nontrivial B] : ∃ e : B ⟶ A, f ≫ e = 𝟙 A := by
  subst hA
  let _ : Algebra K B := f.hom.toRingHom.toAlgebra
  have : Algebra.FinitePresentation K B := hf.finitePresentation
  obtain ⟨e⟩ : Nonempty (B →ₐ[K] K) := by
    by_contra he
    exact not_isNilpotent_one (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := K) (S := B) K
      (c := 1) fun φ => (he ⟨φ⟩).elim)
  refine ⟨CommAlgCat.ofHom { (e : B →+* K) with
    commutes' := fun c => ?_ }, ?_⟩
  · change e (algebraMap k B c) = _
    rw [← f.hom.commutes c]
    exact e.commutes _
  · ext c
    exact e.commutes c

/-- Points over an algebraically closed field receive maps from the points smooth over them. -/
theorem nonempty_hom_of_smooth {W : ClassicalPrestack k} {z b : W.obj} (hz : W.p.obj z = .of k K)
    (m : z ⟶ b) (hm : (W.p.map m).hom.toRingHom.Smooth) [Nontrivial (W.p.obj b)] :
    Nonempty (b ⟶ z) := by
  obtain ⟨e, he⟩ := exists_comp_eq_id_of_smooth hz (W.p.map m) hm
  obtain ⟨χ, -, -⟩ := W.existsUnique_factor m (𝟙 z) e (he.trans (W.p.map_id z).symm)
  exact ⟨χ⟩

end SatakeTheory.HeckeSlices

end
