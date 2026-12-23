import Canon.Lemmas.SatakeTheory.Existence.Proofs.ReachedMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumLift
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.InverseMorphisms
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Transport of chains to a part that reaches the steps

Let a map of operations reach all steps and labels.  Then transport of chains is fully faithful and
reaches the chains whose points agree and are disjoint as those of the whole.

## Main results

* `SatakeTheory.LocalHecke.bijective_map_localTransport`: maps of chains.
* `SatakeTheory.LocalHecke.exists_hom_localTransport`: the chains that are reached.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap colour)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
  (hr : ReachesSteps f)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of chains over an operation that fix the algebra. -/
theorem isMapOver_of_fibreHom {a b : (localFibre hL ρ).obj} (φ : a ⟶ b)
    (e : (localFibre hL ρ).p.obj a = (localFibre hL ρ).p.obj b)
    (h : (localFibre hL ρ).p.map φ = eqToHom e) :
    IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) φ.1 :=
  ⟨a.2, b.2, e, Prod.ext ((fiber_map_fst _ φ).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm) h⟩

include hH hr

/-- **Chains over the whole have the maps of their images** when all steps are reached. -/
theorem bijective_map_localTransport (b b' : (localFibre hL ρ).obj) :
    Function.Bijective ((localTransport hL f).map : (b ⟶ b') → _) := by
  refine bijective_map_of_fibres (fun {b b'} φ e h => ?_) b b'
  let p := RootedChainPoint.toBase k H X
  have hlift := exists_isHomLift_of_leftFibrations hL
  have ht := isMapOver_transportHom hlift f (p := p)
  obtain ⟨χ, ⟨hχ, hχt⟩, hu⟩ := existsUnique_hom_of_reachesSteps hH hr (ht b')
    (((ht b).comp (isMapOver_of_fibreHom hL φ e h)).congr (Category.comp_id f))
  have htr := fun χ : b ⟶ b' => (existsUnique_transportMap p hlift
    (existsUnique_factor_of_leftFibrations hL) f χ).choose_spec
  obtain ⟨_, _, hab, e'⟩ := id hχ
  have conj : ∀ {A B A' B' : CommAlgCat.{u} k} (f : A ⟶ B) (i : A' = A) (j : B = B')
      (l : A' = B') (l' : A = B), eqToHom i ≫ f ≫ eqToHom j = eqToHom l ↔ f = eqToHom l' := by
    rintro _ _ _ _ f rfl rfl rfl _
    simp
  let χ' : b ⟶ b' := ⟨χ, IsHomLift.of_fac' _ _ _ b.2 b'.2 ((congrArg Prod.fst e').trans (by simp))⟩
  refine ⟨χ', Subtype.ext ((htr χ').2 φ.1 ⟨Prod.ext (fiber_map_fst p φ) ?_, hχt.symm⟩).symm,
    fun ψ hψ => Subtype.ext (hu ψ.1 ⟨isMapOver_of_fibreHom hL ψ hab ?_, ?_⟩)⟩
  · exact h.trans ((conj _ _ _ e hab).2 (congrArg Prod.snd e')).symm
  · refine (conj _ _ _ e hab).1 (((congrArg Prod.snd (htr ψ).1.1).symm.trans ?_).trans h)
    exact congrArg (localFibre hL σ).p.map hψ
  · exact (htr ψ).1.2.symm.trans (congrArg (transportHom p hlift f b ≫ ·.1) hψ)

/-- **Chains with points that agree and are disjoint as those of the whole** come from chains over
the whole. -/
theorem exists_hom_localTransport {a : (localFibre hL σ).obj}
    (ha : a ∈ (labelledPoints hL σ).locus (Setoid.ker (labelMap f))
      ((colour ρ).cluster.comap (labelMap f))) :
    ∃ (b : (localFibre hL ρ).obj) (φ : (localTransport hL f).obj b ⟶ a),
      (localFibre hL σ).p.IsHomLift (𝟙 ((localFibre hL σ).p.obj a)) φ := by
  obtain ⟨c, m, hm⟩ := exists_isMapOver_of_reachesSteps hH hr a.1 a.2 ha.1 ha.2
  obtain ⟨hc, -⟩ := id hm
  obtain ⟨χ, ⟨⟨_, _, hab, e⟩, -⟩, -⟩ := IsMapOver.existsUnique_factor (g := 𝟙 _)
    (fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c))
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f ⟨c, hc⟩)
    (hm.congr (Category.comp_id f).symm)
  let b := (localTransport hL f).obj ⟨c, hc⟩
  exact ⟨⟨c, hc⟩, ⟨χ, IsHomLift.of_fac' _ _ _ b.2 a.2 ((congrArg Prod.fst e).trans (by simp; rfl))⟩,
    IsHomLift.of_fac' _ _ _ hab rfl ((congrArg Prod.snd e).trans (by simp; rfl))⟩

end SatakeTheory.LocalHecke

end
