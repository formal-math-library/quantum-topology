import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.StratumBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing
import Canon.Lemmas.MainEquivalence.Truncation.StepCharts

/-!
# Charts that reach the new rational points suffice

Let every rational point of an open part that is not in a smaller one come from a class of smooth
charts.  A crystal that vanishes on the smaller part and has no homology on these charts has none on
the charts of the larger part.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartHomology_of_zeroOver`: charts in the smaller part.
* `SatakeTheory.MainEquivalence.isZero_chartHomology_of_forall_mem`: charts in the larger one.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {U U' : ObjectProperty X.obj}
  {Q : StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- Crystals that vanish over an open part have no homology on the charts in it. -/
theorem isZero_chartHomology_of_zeroOver (hU : X.IsOpenPart U) (hQ : ZeroOver {a | U a} Q)
    {w : Chart X} (hw : U w.1) : IsZero ((chartHomology w).obj Q) := by
  have := w.2.1
  exact (isZero_chartHomology_iff w.1 w.2.2 Q).2 ((toComplex w.1 ⋙
    DerivedCategory.homologyFunctor _ 0).map_isZero (isZero_chartRestriction hU.of_hom hQ hw))

/-- **Charts that reach the new rational points suffice**: a crystal that vanishes on the smaller
open part and has no homology on these charts has none on any chart of the larger one. -/
theorem isZero_chartHomology_of_forall_mem [IsAlgClosed k]
    (hX : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (t b : X.obj) (m : x ⟶ b) (_ : t ⟶ b),
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
          Algebra.Smooth k (X.p.obj t) ∧ X.HasInfinitesimalLifting t)
    (hp : ∀ a b : Chart X, HaveSmoothCoproduct a.1 b.1) (hU : X.IsOpenPart U)
    (hU' : X.IsOpenPart U') {𝒞 : Set (Chart X)}
    (h𝒞 : ∀ x, Function.Bijective (algebraMap k (X.p.obj x)) → U' x → ¬ U x →
      ∃ c ∈ 𝒞, Nonempty (c.1 ⟶ x)) (hQ : ZeroOver {a | U a} Q)
    (hb : ∀ c ∈ 𝒞, IsZero ((chartHomology c).obj Q)) {w : Chart X} (hw : U' w.1) :
    IsZero ((chartHomology w).obj Q) := by
  have := w.2.1
  refine (isZero_chartHomology_iff w.1 w.2.2 Q).2 (isZero_chartModule_of_smooth fun p => ?_)
  have h := exists_smooth_of_rational hU' hX
    (Q := fun x => ∃ v : Chart X, v.1 = x ∧ IsZero ((chartHomology v).obj Q))
    (fun t v f ht ht' hv hv' => ?_) hw p
  · obtain ⟨_, b, m, n, -, ⟨q, rfl⟩, v, rfl, hv⟩ := h
    obtain ⟨d, i, j, hd, hi, hj⟩ := hp w v
    obtain ⟨s, ⟨rfl, -⟩, -⟩ := hd m n
    have := v.2.1
    have hd := smooth_of_smooth_map hi
    refine ⟨d, hd, i, hi, ⟨PrimeSpectrum.comap (X.p.map s).hom.toRingHom q, ?_⟩, ?_⟩
    · rw [Functor.map_comp]
      rfl
    · let := (X.p.map j).hom.toRingHom.toAlgebra
      have : IsScalarTower k (X.p.obj v.1) (X.p.obj d) :=
        .of_algebraMap_eq fun r => ((X.p.map j).hom.commutes r).symm
      obtain ⟨e⟩ := nonempty_chartModule_iso j hj
      exact ((SmoothCrystals.inverseImage k _ _).map_isZero
        ((isZero_chartHomology_iff v.1 v.2.2 Q).1 hv)).of_iso (e.app Q).symm
  by_cases h : U v
  · obtain ⟨I, hI⟩ := hU.exists_ideal t
    let := ((RingEquiv.ofBijective _ hv).symm.toMulEquiv.isField (Field.toIsField k)).toField
    obtain ⟨r, hr, hrv⟩ : ∃ r ∈ I, (X.p.map f).hom r ≠ 0 := by
      by_contra! h₀
      exact bot_ne_top ((Ideal.map_eq_bot_iff_le_ker _).2 h₀ ▸ (hI v f).1 h)
    obtain ⟨d, m, e, hm, hms, -⟩ := exists_away t (g := r)
      (q := PrimeSpectrum.comap (X.p.map f).hom.toRingHom ⊥) hrv
    obtain ⟨g, hg⟩ := exists_hom_away e hm (isUnit_iff_ne_zero.2 hrv)
    have hd : U d := (hI d m).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) (by
      rw [hm]
      exact (IsLocalization.Away.algebraMap_isUnit r).map e.hom.hom))
    exact ⟨d, d, m, 𝟙 d, g, hms, hg, ⟨d, smooth_of_smooth_map hms, ht'.away m r e hm⟩, rfl,
      isZero_chartHomology_of_zeroOver hU hQ hd⟩
  · obtain ⟨c, hc, ⟨g⟩⟩ := h𝒞 v hv hv' h
    obtain ⟨b, m, n, hb', hm, -⟩ := hp ⟨t, ht, ht'⟩ c
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hb' f g
    exact ⟨c.1, b, m, n, s, hm, hs, c, rfl, hb c hc⟩

end SatakeTheory.MainEquivalence

end
