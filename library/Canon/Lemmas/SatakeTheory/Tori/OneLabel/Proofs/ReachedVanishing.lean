import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusDescent
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeSheaf

/-!
# D-modules that vanish after a morphism reached smooth locally

A morphism of prestacks in groupoids may reach every point of its target smooth locally, as the
gerbe of square roots of a line does.  A D-module on the target then vanishes along a morphism `q`
when its pullback vanishes on the points over `q`.

## Main definitions

* `SatakeTheory.Tori.reached Φ`: the points that receive a morphism from an image under `Φ`.

## Main results

* `SatakeTheory.Tori.holdsSmoothLocally_squareRoot`: every line has square roots smooth locally.
* `SatakeTheory.Tori.isZero_obj_sheafPullback_of_reached`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.Tori

section Reach

variable {k : Type u} [CommRing k] {W' W O : ClassicalPrestack k}

/-- The points that receive a morphism from the image of a point. -/
def reached (Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) : ObjectProperty W.obj := fun w =>
  ∃ a, Nonempty (Φ.obj a ⟶ w)

/-- A morphism that reaches all points smooth locally does so after base change. -/
theorem holdsSmoothLocally_reached_fiberProductSnd {Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (h : HoldsSmoothLocally (reached Φ)) (q : O.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    HoldsSmoothLocally (reached (fiberProductSnd Φ q)) := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := O
  obtain ⟨F, hF⟩ := q
  change C ⥤ W.obj at F
  change F ⋙ W.p = p at hF
  subst hF
  intro x s
  obtain ⟨b, m, ⟨a, ⟨g⟩⟩, hm, s', hs'⟩ := h (F.obj x) s
  obtain ⟨y, μ, e, hμ, hsm, hs⟩ := exists_smooth_map x (W.p.map m) hm s'
  obtain ⟨θ, -, -⟩ := W.existsUnique_factor m (F.map μ) (eqToHom e) hμ.symm
  obtain ⟨z, η, he, -, hη⟩ := exists_vertical_hom Φ (g ≫ θ)
  have : IsIso (W.p.map η) := by
    rw [hη]
    infer_instance
  have := W.isStronglyCocartesian η
  have : IsIso η := Functor.IsStronglyCocartesian.isIso_of_base_isIso W.p (W.p.map η) η
  refine ⟨y, μ, ⟨⟨z, y, asIso η, IsHomLift.of_fac' _ _ _ (Φ.w_obj z)
    (he.symm.trans (Φ.w_obj z)) ?_⟩, ⟨𝟙 y⟩⟩, hsm, hs' ▸ hs⟩
  simp [hη]

/-- Zariski locally every point has a square root of a line. -/
theorem holdsSmoothLocally_squareRoot (L : StackLine W) :
    HoldsSmoothLocally fun w : W.obj => ∃ Q : SquareRootPoint L, Q.point = w := fun x q => by
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := L.module x) q
  let S := Localization.Away (ψ y)
  let f : W.p.obj x ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (W.p.obj x) S)
  obtain ⟨q', hq'⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap (W.p.obj x) S)) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (ψ y)]
    exact hψ
  obtain ⟨b, m, e, hm, hs, hr⟩ := exists_smooth_map x f
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
      (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (ψ y)))).2 q'
  have hu : IsUnit ((W.p.map m).hom (ψ y)) := by
    rw [hm]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) (ψ y)).map (eqToHom e).hom.toRingHom
  let v : (trivialisations L).obj b := ⟨L.map m y,
    span_singleton_eq_top (σ := (W.p.map m).hom.toRingHom) _ (L.map_smul m)
      (L.span_range_map m) y ψ hu⟩
  exact ⟨b, m, ⟨(trivialisedGerbeMap L).obj
    ((sqrtSection (universalTrivialisation L)).obj ⟨b, v⟩), rfl⟩, hs, hq' ▸ hr⟩

end Reach

section Vanish

variable {k : Type u} [Field k] [CharZero k] {W' W O : ClassicalPrestack k}

/-- Pullback of D-modules along a composite. -/
theorem sheafPullback_deRhamMap_comp (F : O.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    (G : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) : sheafPullback (deRhamMap (F.comp G)) =
      sheafPullback (deRhamMap G) ⋙ sheafPullback (deRhamMap F) := by
  rw [← sheafPullback_comp]
  exact congrArg sheafPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))

/-- A D-module that a conservative pullback sends to zero is zero. -/
theorem isZero_of_isZero_obj_sheafPullback {q : O.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hq : IsConservative (dmodPullback q)) {M : qcohHo.obj (op (deRham W))}
    (hM : IsZero ((sheafPullback (deRhamMap q)).obj M)) : IsZero M := by
  have hz := Prestack.isStableCategory_qcoh (deRham W)
  have := hz.quasicategory
  have := Prestack.quasicategory_qcoh (deRham O)
  have : HasZeroObject (qcohHo.obj (op (deRham W))) := hasZeroObject_hoFunctor hz.exists_zero
  have : (sheafPullback (deRhamMap q)).ReflectsIsomorphisms := hq.reflectsIsomorphisms_hoFunctor
  have h₀ := isZero_obj_sheafPullback (deRhamMap q) (isZero_zero (qcohHo.obj (op (deRham W))))
  let f := (isZero_zero (qcohHo.obj (op (deRham W)))).to_ M
  have : IsIso ((sheafPullback (deRhamMap q)).map f) := by
    rw [h₀.eq_of_src ((sheafPullback (deRhamMap q)).map f) (h₀.iso hM).hom]
    infer_instance
  have := isIso_of_reflects_iso f (sheafPullback (deRhamMap q))
  exact (isZero_zero _).of_iso (asIso f).symm

/-- A D-module vanishes along `q` if it does on the points over `q` of a morphism that reaches all
points smooth locally. -/
theorem isZero_obj_sheafPullback_of_reached {Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (h : HoldsSmoothLocally (reached Φ)) (q : O.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {M : qcohHo.obj (op (deRham W))}
    (hM : IsZero ((sheafPullback (deRhamMap (fiberProductFst Φ q))).obj
      ((sheafPullback (deRhamMap Φ)).obj M))) : IsZero ((sheafPullback (deRhamMap q)).obj M) := by
  refine isZero_of_isZero_obj_sheafPullback (isConservative_dmodPullback_of_reached
    (fiberProductSnd Φ q) fun x _ p => ?_) ?_
  · obtain ⟨b, m, ⟨z, hz⟩, hm⟩ := holdsSmoothLocally_reached_fiberProductSnd h q x p
    exact ⟨z, b, m, hz, hm⟩
  have := Prestack.quasicategory_qcoh (deRham (fiberProduct Φ q))
  have := Prestack.quasicategory_qcoh (deRham W)
  obtain ⟨i⟩ := (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap
    (LanglandsTheory.Hecke.pairTransformation Φ q)).nonempty_iso_hoFunctor
  exact hM.of_iso ((eqToIso (sheafPullback_deRhamMap_comp _ Φ).symm ≪≫ i ≪≫
    eqToIso (sheafPullback_deRhamMap_comp _ q)).symm.app M)

end Vanish

end SatakeTheory.Tori

end
