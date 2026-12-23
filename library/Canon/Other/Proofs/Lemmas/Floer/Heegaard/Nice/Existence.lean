import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Admissible
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscSystemPush
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Realisation
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SlideStep
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne

/-!
# Nice diagrams by beta moves

In a class of systems of curves on the surface of a diagram closed under fingers in charts and
slides at sites, some system is nice: fingers make all regions polygons, and the algorithm on the
map of polygons does the rest. So from a diagram of a manifold beta moves lead to a nice diagram
of it.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_of_closed`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_betaMoves`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- In a class of systems of a diagram closed under fingers in charts and slides at sites, some
system is nice, with further base points. -/
theorem exists_isNice_of_closed
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hmove : ∀ c, Good c → ∀ χ : (c.addBases z).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (d.addBases z))
    (hsite : ∀ c, Good c → ∀ site : (c.addBases z).SlideSite H.orientation,
      ∃ d, Good d ∧ d.addBases z = site.slidSystem)
    (hH : Good H.curves) :
    ∃ c, Good c ∧ (c.addBases z).IsNice H.orientation := by
  rcases Nat.eq_zero_or_pos (H.genus + H.numBasepoints - 1) with hm | hm
  · exact ⟨_, hH, H.isNice_addBases_of_eq_zero hm z⟩
  obtain ⟨c, hc, hpoly⟩ := H.exists_hasPolygonRegions_of_fingers z Good hgood hmove hm hH
  refine H.exists_isNice_of_realised z Good hgood (fun c hc hpoly F t a h => ?_)
    (fun c hc hpoly F t e h => ?_) hc hpoly
  · obtain ⟨hz, H', hc'⟩ := hgood c hc
    obtain ⟨χ, hχ⟩ := H.exists_fingerChart_iso_addBases z hc' hz hpoly F h
    obtain ⟨d, hd, hf⟩ := hmove c hc χ
    obtain ⟨-, _, hα, hβ, hαd, hβd, ht, -⟩ := hgood d hd
    obtain ⟨F₀⟩ : Nonempty ((d.addBases z).CurveFrame H.orientation) :=
      exists_frame ht hα hβ hαd hβd
    exact ⟨d, hd, (hχ _ F₀ hf).1, (hχ _ F₀ hf).2⟩
  · obtain ⟨hz, H', hc'⟩ := hgood c hc
    obtain ⟨site, hp, F', hF'⟩ := H.exists_slideSite_iso_addBases z hc' hz hm hpoly F h
    obtain ⟨d, hd, he⟩ := hsite c hc site
    refine ⟨d, hd, ?_⟩
    rw [he]
    exact ⟨hp, F', hF'⟩

variable {H}

/-- From a diagram of a manifold beta moves lead to a nice diagram of it. -/
theorem exists_isNice_betaMoves {M : Type} [TopologicalSpace M] [T2Space M]
    (hM : H.DefinesManifold M) :
    ∃ H', Relation.ReflTransGen IsBetaMove H H' ∧ H'.DefinesManifold M ∧ H'.IsNice := by
  obtain ⟨c, ⟨-, H', hc, hr, hM'⟩, hn⟩ := H.exists_isNice_of_closed
    (Fin.elim0 : Fin 0 → H.surface)
    (fun c => (∀ i : Fin 0, Fin.elim0 i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H' ∧
      Relation.ReflTransGen IsBetaMove H H' ∧ H'.DefinesManifold M)
    (fun c hc => ⟨hc.1, hc.2.imp fun _ h => h.1⟩)
    (fun c ⟨hz, H', hc, hr, hM⟩ χ => by
      obtain ⟨d, H'', f, hz', hd, hr', hf, hiso, hb⟩ := exists_fingerMove_addBases hz hc χ
      obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩ := hc
      obtain ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', rfl⟩ := hd
      obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hiso
      exact ⟨d, ⟨hz', _, ⟨_, _, _, _, _, _, _, _, rfl⟩, hr' hr,
        hM.of_push hΦ.continuous h0 (d := d) hf.alpha_eq hb
          ⟨_, _, _, _, _, _, _, _, rfl⟩⟩, hf⟩)
    (fun c ⟨hz, H', hc, hr, hM⟩ site => by
      obtain ⟨d, H'', hz', hd, hr', hM', he, -⟩ := exists_slideMove_addBases (M := M) hz hc site
      exact ⟨d, ⟨hz', H'', hd, hr' hr, hM' hM⟩, he⟩)
    ⟨fun i => i.elim0, H, H.isCurveChange_self, .refl, hM⟩
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩ := hc
  exact ⟨_, hr, hM', H.isNice_of_addBases hn⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
