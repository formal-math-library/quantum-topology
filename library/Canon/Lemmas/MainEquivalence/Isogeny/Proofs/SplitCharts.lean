import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SliceCoproducts
import Canon.Lemmas.MainEquivalence.Truncation.StepCharts

/-!
# Charts of central coverings

The points over the algebraically closed ground field in the slice of a central covering at a chart
lie in exactly one translate of the chart.  So the translates are disjoint and cover the slice, and
the chart is split.

## Main results

* `SatakeTheory.MainEquivalence.exists_finiteType_slice`: slices have enough points of finite type.
* `SatakeTheory.MainEquivalence.IsCentralCovering.isSplitChart`: charts are split.
* `SatakeTheory.MainEquivalence.IsCentralCovering.isTorsorPoint`: the case of a single translation.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open LanglandsSpectral (sliceTotal)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- Points of a slice descend to algebras of finite type if their points of the source do. -/
theorem exists_finiteType_slice (hV : V.HasAffineDiagonal) {v : V.obj}
    [Algebra.FiniteType k (V.p.obj v)] (x : (sliceTotal T v).obj)
    (hx : ∃ (b : W.obj) (_ : b ⟶ x.1), Algebra.FiniteType k (W.p.obj b)) :
    ∃ (x' : (sliceTotal T v).obj) (_ : x' ⟶ x),
      Algebra.FiniteType k ((sliceTotal T v).p.obj x') := by
  obtain ⟨x, x'⟩ := x
  change v ⟶ T.obj x at x'
  obtain ⟨b, f, hb⟩ := hx
  obtain ⟨u, m, n, hu, hf⟩ := hV (T.obj b) v
  obtain ⟨b', g, e, hg⟩ := exists_lift_iso_of_eq T.w b (V.p.map m)
  obtain ⟨s, hs, hms⟩ := V.exists_factor m (T.map g) e.hom hg
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hu (T.map f) x'
  obtain ⟨h, hh, hgh⟩ := exists_factor_of_eq T.w g f (e.inv ≫ V.p.map r) (by
    refine Eq.trans ?_ (congrArg (· ≫ _) hg).symm
    rw [Category.assoc, e.hom_inv_id_assoc, ← V.p.map_comp, hr]
    rfl)
  have hsh : s ≫ T.map h = r := V.hom_ext_of_factor m
    (((V.p.map_comp _ _).trans (congrArg₂ (· ≫ ·) hs hh)).trans (e.hom_inv_id_assoc _))
    (by rw [← Category.assoc, hms, ← T.map_comp, hgh, hr])
  refine ⟨⟨b', n ≫ s⟩, ⟨h, ?_⟩, ?_⟩
  · change (n ≫ s) ≫ T.map h = x'
    rw [Category.assoc, hsh, hr']
  · have := hf (by rwa [← T.w] at hb) inferInstance
    have : Algebra.FiniteType k (V.p.obj (T.obj b')) := .equiv this (CommAlgCat.algEquivOfIso e)
    change Algebra.FiniteType k (W.p.obj b')
    rwa [← T.w]

variable {Γ : Type*} [Group Γ] {ρ : Γ →* W.baseCenter} {Ξ : Type*}
  {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} {θ : ∀ ξ, T ⟶ (t ξ).comp T} [IsAlgClosed k]

/-- Points over the ground field lie in exactly one translate. -/
theorem IsCentralCovering.exists_point (hT : IsCentralCovering ρ θ) {c : W.obj}
    (x : (sliceTotal T (T.obj c)).obj) [Algebra.FiniteType k ((sliceTotal T (T.obj c)).p.obj x)]
    (M : Ideal ((sliceTotal T (T.obj c)).p.obj x)) [M.IsMaximal] :
    ∃ (y : (sliceTotal T (T.obj c)).obj) (f : x ⟶ y), IsField ((sliceTotal T (T.obj c)).p.obj y) ∧
      RingHom.ker ((sliceTotal T (T.obj c)).p.map f).hom = M ∧
        ∃! ξ : Ξ, Nonempty (translatedPoint θ c ξ ⟶ y) := by
  obtain ⟨σ, hσ⟩ := Unicity.exists_algHom_ker_eq (k := k) M
  obtain ⟨y, f, e, hf⟩ := (sliceTotal T (T.obj c)).exists_lift_iso x (CommAlgCat.ofHom σ)
  have hy : Function.Bijective (algebraMap k ((sliceTotal T (T.obj c)).p.obj y)) :=
    (funext fun r => (CommAlgCat.algEquivOfIso e).commutes r :
      ⇑(CommAlgCat.algEquivOfIso e) = algebraMap k _) ▸ (CommAlgCat.algEquivOfIso e).bijective
  refine ⟨y, f, (RingEquiv.ofBijective _ hy).symm.toMulEquiv.isField (Field.toIsField k), ?_, ?_⟩
  · rw [← hσ, hf]
    ext r
    exact (CommAlgCat.algEquivOfIso e).map_eq_zero_iff
  · obtain ⟨ξ, ⟨g, hg⟩, hu⟩ := hT.existsUnique_translation (b := y.1) hy y.2
    exact ⟨ξ, ⟨⟨g, hg⟩⟩, fun ξ' ⟨g'⟩ => hu ξ' ⟨g'.1, g'.2⟩⟩

/-- The translates of a chart of a central covering cover its slice, smooth locally. -/
theorem IsCentralCovering.exists_smooth_translate (hT : IsCentralCovering ρ θ)
    (hW : W.HasAffineDiagonal) (hV : V.HasAffineDiagonal)
    (hd : ∀ b : W.obj, ∃ (b' : W.obj) (_ : b' ⟶ b), Algebra.FiniteType k (W.p.obj b')) {c : W.obj}
    [Algebra.FiniteType k (W.p.obj c)] (x : (sliceTotal T (T.obj c)).obj)
    (p : PrimeSpectrum ((sliceTotal T (T.obj c)).p.obj x)) : ∃ (ξ : Ξ)
      (y : (sliceTotal T (T.obj c)).obj) (m : x ⟶ y), Nonempty (translatedPoint θ c ξ ⟶ y) ∧
        ((sliceTotal T (T.obj c)).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((sliceTotal T (T.obj c)).p.map m).hom.toRingHom) := by
  let S := sliceTotal T (T.obj c)
  have : Algebra.FiniteType k (V.p.obj (T.obj c)) := by rwa [T.w_obj]
  obtain ⟨x', f, hx'⟩ := exists_finiteType_slice hV x (hd x.1)
  obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal _
    (PrimeSpectrum.comap (S.p.map f).hom.toRingHom p).2.ne_top
  obtain ⟨y₀, f₀, hy₀, hM', ξ, ⟨g⟩, -⟩ := hT.exists_point x' M
  obtain ⟨y, m, n, hm, hy⟩ := hT.exists_smooth_coproduct hW hV ξ x'
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hy f₀ g
  have : IsDomain (S.p.obj y₀) := hy₀.isDomain
  obtain ⟨b, m', n', hm', hp⟩ := exists_smooth_pushout f hm (p := p) (by
    refine (isOpenMap_comap_of_smooth hm).isOpen_range.stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes _ ⟨M, hM.isPrime⟩).1 hpM)
      ⟨PrimeSpectrum.comap (S.p.map s).hom.toRingHom ⊥, PrimeSpectrum.ext (Eq.trans ?_ hM')⟩
    rw [← hs, Functor.map_comp]
    rfl)
  exact ⟨ξ, b, m', ⟨n ≫ n'⟩, hm', hp⟩

/-- **Charts of a central covering are split.** -/
theorem IsCentralCovering.isSplitChart (hT : IsCentralCovering ρ θ) (hW : W.HasAffineDiagonal)
    (hV : V.HasAffineDiagonal)
    (hd : ∀ b : W.obj, ∃ (b' : W.obj) (_ : b' ⟶ b), Algebra.FiniteType k (W.p.obj b')) {c : W.obj}
    [Algebra.FiniteType k (W.p.obj c)] (hc : HasSmoothElements (coyoneda.obj (op (T.obj c)))) :
    IsSplitChart hT.map_centre θ c := by
  let S := sliceTotal T (T.obj c)
  have : Algebra.FiniteType k (V.p.obj (T.obj c)) := by rwa [T.w_obj]
  have hf (ξ : Ξ) : Algebra.FiniteType k (S.p.obj (translatedPoint θ c ξ)) :=
    ((t ξ).w_obj c).symm ▸ ‹Algebra.FiniteType k (W.p.obj c)›
  refine ⟨hc, fun ξ => ⟨fun x => ?_, fun {x} hx g z h => ?_, fun {x} g g' => ?_⟩,
    fun {ξ ξ'} h x g g' => ?_, fun x _ p => ?_⟩
  · obtain ⟨x', f, hx'⟩ := exists_finiteType_slice hV x (hd x.1)
    obtain ⟨y, m, n, hm, hy⟩ := hT.exists_smooth_coproduct hW hV ξ x'
    obtain ⟨y', m', n', hm', hy'⟩ := CoarseFunctor.exists_smooth_coproduct_of_hom f hm hy
    exact ⟨y', m', n', hm', hy'⟩
  · exact hT.eq_one hx (W.hom_ext_of_factor g.1 (((ρ z).2 x.1).trans (W.p.map_id _).symm)
      ((congrArg Subtype.val h).trans (Category.comp_id _).symm))
  · have := CoarseFunctor.isIso_transformation_app (θ ξ) c
    obtain ⟨n, e, z, he, h⟩ := hT.exists_idempotents (g := g.1) (g' := g'.1)
      ((cancel_epi ((θ ξ).toNatTrans.app c)).1 (g.2.trans g'.2.symm))
    exact ⟨n, e, z, he, fun i y φ hφ => Subtype.ext (h i φ.1 hφ)⟩
  · by_contra hx
    have := not_subsingleton_iff_nontrivial.1 hx
    obtain ⟨y, m, n, hy, hfy⟩ := hasAffineDiagonal_sliceTotal hW hV T (T.obj c)
      (translatedPoint θ c ξ) (translatedPoint θ c ξ')
    obtain ⟨s, -⟩ := hy g g'
    have := (S.p.map s).hom.toRingHom.domain_nontrivial
    have := hfy (hf ξ) (hf ξ')
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (S.p.obj y)
    obtain ⟨y₀, f, -, -, hu⟩ := hT.exists_point y M
    exact h (hu.unique ⟨m ≫ f⟩ ⟨n ≫ f⟩)
  · exact hT.exists_smooth_translate hW hV hd x p

/-- If there is only one translation, a chart of a central covering is a torsor point. -/
theorem IsCentralCovering.isTorsorPoint [Subsingleton Ξ] (hT : IsCentralCovering ρ θ)
    (hW : W.HasAffineDiagonal) (hV : V.HasAffineDiagonal)
    (hd : ∀ b : W.obj, ∃ (b' : W.obj) (_ : b' ⟶ b), Algebra.FiniteType k (W.p.obj b')) {c : W.obj}
    [Algebra.FiniteType k (W.p.obj c)] (hc : HasSmoothElements (coyoneda.obj (op (T.obj c))))
    (ξ : Ξ) : IsTorsorPoint (sliceCentre T ρ hT.map_centre (T.obj c)) (translatedPoint θ c ξ) where
  toIsPseudoTorsorPoint := (hT.isSplitChart hW hV hd hc).isPseudoTorsorPoint ξ
  isLocallyReached x p := by
    obtain ⟨ξ', y, m, h, hm, hp⟩ := hT.exists_smooth_translate hW hV hd (c := c) x p
    exact ⟨y, m, hm, hp, (), Subsingleton.elim ξ' ξ ▸ h⟩

end SatakeTheory.MainEquivalence

end
