import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Localisations and field extensions of points of prestacks

Points may be localised at elements of their algebras, so smooth charts may be taken with
coordinates.  Two points over fields at one prime have a common extension over an algebraically
closed field.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsLocallyReached.exists_coordinates`: coordinates.
* `DerivedGeometry.ClassicalPrestack.exists_field_extension`: common extensions.
-/

noncomputable section

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **Localisations of points** near a prime. -/
theorem exists_localization {a : X.obj} {g : X.p.obj a} {p : PrimeSpectrum (X.p.obj a)}
    (hg : g ∉ p.asIdeal) : ∃ (b : X.obj) (m : a ⟶ b), (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        ∃ e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj b,
          X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a)
            (Localization.Away g)) ≫ e.hom := by
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away g)))
  have h : (X.p.map m).hom.toRingHom = (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
      (algebraMap (X.p.obj a) (Localization.Away g)) := by
    rw [hm]
    rfl
  refine ⟨b, m, ?_, ?_, e, hm⟩
  · rw [h]
    exact (RingHom.Smooth.holdsForLocalizationAway (S := Localization.Away g) g).comp
      (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  · have h1 :
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap (X.p.obj a) (Localization.Away g))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hg
    obtain ⟨q, rfl⟩ := h1
    refine ⟨PrimeSpectrum.comap (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.toRingHom q, ?_⟩
    rw [h, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    ext r
    simp

/-- A map of points extends to localisations. -/
theorem exists_hom_localization {a b a' b' : X.obj} (n : a ⟶ b) {g : X.p.obj a} {m : a ⟶ a'}
    {e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj a'}
    (hm : X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a)
      (Localization.Away g)) ≫ e.hom) {m' : b ⟶ b'}
    {e' : CommAlgCat.of k (Localization.Away ((X.p.map n).hom g)) ≅ X.p.obj b'}
    (hm' : X.p.map m' = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b)
      (Localization.Away ((X.p.map n).hom g))) ≫ e'.hom) : ∃ n' : a' ⟶ b', m ≫ n' = n ≫ m' := by
  let l : CommAlgCat.of k (Localization.Away g) ⟶ X.p.obj b' :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers g)
      (f := (X.p.map (n ≫ m')).hom) fun ⟨_, r, hr⟩ => by
        subst hr
        rw [map_pow]
        refine IsUnit.pow r ?_
        rw [Functor.map_comp, hm']
        exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ((X.p.map n).hom g))
          ((X.p.map n).hom g)).map e'.hom.hom.toRingHom)
  obtain ⟨χ, -, hχ⟩ := X.exists_factor m (n ≫ m') (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  exact ⟨χ, hχ⟩

/-- **Charts with coordinates** reach the points that are reached by smooth charts. -/
theorem IsLocallyReached.exists_coordinates {k : Type u} [Field k] {X : ClassicalPrestack k}
    {Λ : Type v} {c : Λ → X.obj} {b : X.obj} (hb : X.IsLocallyReached RingHom.Smooth c b)
    (hc : ∀ l, X.HasInfinitesimalLifting (c l) ∧ Algebra.Smooth k (X.p.obj (c l)))
    (p : PrimeSpectrum (X.p.obj b)) : ∃ (a d : X.obj) (m : b ⟶ d) (_ : a ⟶ d),
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
          X.HasInfinitesimalLifting a ∧ Algebra.Smooth k (X.p.obj a) ∧
            ∃ e, Nonempty (CoordinateSystem k (X.p.obj a) (Fin e)) := by
  obtain ⟨d, m, hm, ⟨q, rfl⟩, l, ⟨n⟩⟩ := hb p
  obtain ⟨hl, hs⟩ := hc l
  obtain ⟨f, hf, H⟩ := exists_coordinateSystem_away (k := k)
    (PrimeSpectrum.comap (X.p.map n).hom.toRingHom q).asIdeal
  obtain ⟨a, i, hi, -, e, hie⟩ := exists_localization hf
  obtain ⟨d', j, hj, ⟨q', rfl⟩, e', hje⟩ := exists_localization (a := d) (p := q)
    (g := (X.p.map n).hom f) hf
  obtain ⟨n', -⟩ := exists_hom_localization n hie hje
  refine ⟨a, d', m ≫ j, n', ?_, ⟨q', ?_⟩, hl.away i f e hie,
    SatakeTheory.CoarseFunctor.smooth_of_hom i hi, ?_⟩
  · rw [Functor.map_comp]
    exact hm.comp hj
  · rw [Functor.map_comp]
    rfl
  · let _ : Algebra (X.p.obj (c l)) (X.p.obj a) := (X.p.map i).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj (c l)) (X.p.obj a) :=
      .of_algebraMap_eq fun r => ((X.p.map i).hom.commutes r).symm
    have : IsLocalization.Away f (X.p.obj a) := IsLocalization.isLocalization_of_algEquiv
      (.powers f) (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hie) r).symm)
    exact H _

/-- Rings that are isomorphic to an algebraically closed field are algebraically closed fields. -/
theorem isAlgClosed_of_ringEquiv {K L : Type u} [CommRing K] [CommRing L] (e : K ≃+* L)
    (hK : IsField K) (hK' : letI := hK.toField; IsAlgClosed K) (hL : IsField L) :
    letI := hL.toField; IsAlgClosed L :=
  let _ := hK.toField
  let _ := hL.toField
  have := hK'
  IsAlgClosed.of_ringEquiv K L e

/-- **Common extensions** of a point with values in a field and a point that lies over the same
prime, over an algebraically closed field. -/
theorem exists_field_extension {W E : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ E.toBasedCategory) {e₀ e : E.obj} (he : IsField (E.p.obj e))
    (m : e₀ ⟶ e) {w : W.obj} (f : e₀ ⟶ F.obj w)
    (q : PrimeSpectrum (E.p.obj (F.obj w))) (hq : q.asIdeal.comap (E.p.map f).hom.toRingHom =
      RingHom.ker (E.p.map m).hom.toRingHom) :
    ∃ (v : W.obj) (g : w ⟶ v) (n : e ⟶ F.obj v) (hv : IsField (W.p.obj v)),
      (letI := hv.toField; IsAlgClosed (W.p.obj v)) ∧ m ≫ n = f ≫ F.map g := by
  let _ := he.toField
  obtain ⟨L₀, _, i₀, i₀', hi₀⟩ := RingHom.exists_field_comp_eq_comp (E.p.map m).hom.toRingHom
    ((algebraMap (E.p.obj (F.obj w)) q.asIdeal.ResidueField).comp (E.p.map f).hom.toRingHom) (by
      rw [← hq, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField])
  let L := AlgebraicClosure L₀
  let i := (algebraMap L₀ L).comp i₀
  let i' := (algebraMap L₀ L).comp i₀'
  have hi : i.comp (E.p.map m).hom.toRingHom = i'.comp ((algebraMap (E.p.obj (F.obj w))
      q.asIdeal.ResidueField).comp (E.p.map f).hom.toRingHom) :=
    congrArg (algebraMap L₀ L).comp hi₀
  let _ : Algebra k L := (i.comp (algebraMap k (E.p.obj e))).toAlgebra
  let ι : E.p.obj e ⟶ CommAlgCat.of k L := CommAlgCat.ofHom { i with commutes' := fun _ => rfl }
  let ρ : E.p.obj (F.obj w) ⟶ CommAlgCat.of k L := CommAlgCat.ofHom
    { i'.comp (algebraMap (E.p.obj (F.obj w)) q.asIdeal.ResidueField) with
      commutes' := fun c => by
        have h := RingHom.congr_fun hi (algebraMap k (E.p.obj e₀) c)
        have h₁ : (E.p.map m).hom (algebraMap k _ c) = algebraMap k _ c := AlgHom.commutes _ c
        have h₂ : (E.p.map f).hom (algebraMap k _ c) = algebraMap k _ c := AlgHom.commutes _ c
        exact (congrArg (fun z => i' (algebraMap _ _ z)) h₂).symm.trans
          (h.symm.trans (congrArg i h₁)) }
  have hρ : E.p.map m ≫ ι = E.p.map f ≫ ρ := by
    ext r
    exact RingHom.congr_fun hi r
  obtain ⟨x, a, j, ha⟩ := E.exists_lift_iso (F.obj w) ρ
  obtain ⟨v, g, l, hl⟩ := exists_lift_of_hom F w a
  obtain ⟨n, -, hn⟩ := E.exists_factor m (f ≫ a) (ι ≫ j.hom) (by
    rw [Functor.map_comp, ha, reassoc_of% hρ])
  let ε : L ≃ₐ[k] W.p.obj v :=
    CommAlgCat.algEquivOfIso (j ≪≫ E.p.mapIso l ≪≫ eqToIso (F.w_obj v))
  have hv : IsField (W.p.obj v) := MulEquiv.isField (Field.toIsField L) ε.toMulEquiv.symm
  let _ := hv.toField
  exact ⟨v, g, n ≫ l.hom, hv, IsAlgClosed.of_ringEquiv L _ ε.toRingEquiv, by
    rw [reassoc_of% hn, hl]⟩

end DerivedGeometry.ClassicalPrestack

end
