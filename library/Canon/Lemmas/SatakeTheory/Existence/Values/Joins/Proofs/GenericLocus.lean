import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenLifts

/-!
# Labelled points over the generic point of a domain

Finitely many labelled points of a smooth projective curve over a domain agree or are disjoint over
a localisation at one element.

## Main results

* `SatakeTheory.PointLabels.exists_localisation`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement

namespace SatakeTheory.PointLabels

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι] (x : PointLabels X W ι)

/-- **Labelled points over a domain** agree or are disjoint over a localisation. -/
theorem exists_localisation {a : W.obj} (hdom : IsDomain (W.p.obj a)) :
    ∃ (b : W.obj) (m : a ⟶ b), (∀ i j, x.point i a ≠ x.point j a → x.IsDisjoint i j b) ∧
      IsDomain (W.p.obj b) ∧ (W.p.map m).hom.toRingHom.FiniteType ∧
        Function.Injective (W.p.map m).hom := by
  classical
  have key : ∀ i j, ∃ f : W.p.obj a, f ≠ 0 ∧ (x.point i a ≠ x.point j a → ∀ (b : W.obj) (m : a ⟶ b),
      IsReduced (W.p.obj b) → IsUnit ((W.p.map m).hom f) → x.IsDisjoint i j b) := fun i j => by
    obtain ⟨t, ht⟩ := x.cutOut i j a inferInstance
    by_cases h : x.point i a = x.point j a
    · exact ⟨1, one_ne_zero, fun h' => absurd h h'⟩
    obtain ⟨f, hf, hf0⟩ : ∃ f ∈ t, f ≠ 0 := by
      by_contra! h0
      exact h ((ht a (𝟙 a) inferInstance).1.2 fun x hx => by rw [h0 x hx, map_zero])
    exact ⟨f, hf0, fun _ b m hb hu => (ht b m hb).2.2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨f, hf, rfl⟩) hu)⟩
  choose f hf hf' using key
  have := Fintype.ofFinite ι
  let F : W.p.obj a := ∏ p : ι × ι, f p.1 p.2
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => hf p.1 p.2
  obtain ⟨b, m, hu, hb, hfin, hinj⟩ := exists_hom_isUnit hdom hF
  exact ⟨b, m, fun i j h => hf' i j h b m inferInstance (isUnit_of_dvd_unit (map_dvd _
    (Finset.dvd_prod_of_mem (fun p : ι × ι => f p.1 p.2) (Finset.mem_univ (i, j)))) hu), hb, hfin,
      hinj⟩

end SatakeTheory.PointLabels
