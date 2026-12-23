/-
Mapping classes represented by fat maps with words of length one.
-/
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Lemmas.Surface.FatGraph.UnitWords

/-!
# Representatives with unit words

A mapping class represented by a fat map all of whose words have length one and which reaches
every dart contains, up to homotopy, a homeomorphism of finite order: on the graph the map is a
homeomorphism of the thickening which permutes the strips, and the thickening retracts onto the
graph.

## Main results

* `Surface.FatGraph.Represents.exists_homotopic_of_unit`: the homeomorphism of finite order.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {g : FatMap G G} {f : HomeoMod o (∅ : Set S)}

/-- A class represented by a map with unit words which reaches every dart has a member homotopic
to a homeomorphism of finite order that maps strips to strips. -/
theorem Represents.exists_strips_of_unit (hg : Represents g f)
    (h1 : ∀ d, (g.word d).length = 1) (hsurj : ∀ e, ∃ d, e ∈ g.word d) :
    ∃ (φ : homeoGroup o (∅ : Set S)) (θ : G.blowUp.Thickening ≃ₜ S)
      (Ψ : G.blowUp.Thickening ≃ₜ G.blowUp.Thickening) (P : G.blowUp.Dart → G.blowUp.Dart),
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ (∃ m : ℕ, 1 ≤ m ∧ Ψ ^ m = 1) ∧
        (∀ d t y, Ψ (Thickening.mk d t y) = Thickening.mk (P d) t y) ∧
          (θ.symm.trans (Ψ.trans θ) : C(S, S)).Homotopic (φ.1 : C(S, S)) := by
  obtain ⟨θ, φ, gb, F, hφ, hgb, -, hF, hom⟩ := hg
  obtain ⟨Ψ, hm, ⟨P, hP⟩, hΨF⟩ := g.exists_homeomorph_of_unit h1 hsurj
  refine ⟨φ, θ, Ψ, P, hφ, hm, hP, ?_⟩
  obtain ⟨r, -, hr⟩ := G.blowUp.exists_retraction
  have e1 : ((θ : C(G.blowUp.Thickening, S)).comp G.blowUp.toThickening).comp F =
      ((θ.symm.trans (Ψ.trans θ) : C(S, S)).comp (θ : C(G.blowUp.Thickening, S))).comp
        G.blowUp.toThickening :=
    ContinuousMap.ext fun x => by
      show θ (G.blowUp.toThickening (F x)) = θ (Ψ (θ.symm (θ (G.blowUp.toThickening x))))
      rw [θ.symm_apply_apply, hΨF gb F hgb hF]
  rw [e1] at hom
  have e2 := (hom.comp (.refl r)).comp (.refl (θ.symm : C(S, G.blowUp.Thickening)))
  have key : ∀ χ : S ≃ₜ S, ((((χ : C(S, S)).comp (θ : C(_, _))).comp
      G.blowUp.toThickening).comp r).comp (θ.symm : C(S, G.blowUp.Thickening)) |>.Homotopic
      (χ : C(S, S)) := fun χ => by
    have := ((ContinuousMap.Homotopic.refl ((χ : C(S, S)).comp (θ : C(_, _)))).comp hr).comp
      (.refl (θ.symm : C(S, G.blowUp.Thickening)))
    simpa [ContinuousMap.comp_assoc] using this
  exact ((key (θ.symm.trans (Ψ.trans θ))).symm.trans e2).trans (key φ.1)

/-- A class represented by a map with unit words which reaches every dart has a member homotopic
to a homeomorphism of finite order. -/
theorem Represents.exists_homotopic_of_unit (hg : Represents g f)
    (h1 : ∀ d, (g.word d).length = 1) (hsurj : ∀ e, ∃ d, e ∈ g.word d) :
    ∃ (φ : homeoGroup o (∅ : Set S)) (ψ : S ≃ₜ S),
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ (∃ m : ℕ, 1 ≤ m ∧ ψ ^ m = 1) ∧
        (ψ : C(S, S)).Homotopic (φ.1 : C(S, S)) := by
  obtain ⟨φ, θ, Ψ, -, hφ, ⟨m, hm, hΨ⟩, -, hom⟩ := hg.exists_strips_of_unit h1 hsurj
  refine ⟨φ, θ.symm.trans (Ψ.trans θ), hφ, ⟨m, hm, ?_⟩, hom⟩
  have hpow : ∀ (k : ℕ) (z : S), ((θ.symm.trans (Ψ.trans θ)) ^ k) z = θ ((Ψ ^ k) (θ.symm z)) := by
    intro k
    induction k with
    | zero => exact fun z => (θ.apply_symm_apply z).symm
    | succ k ih =>
      intro z
      rw [pow_succ, pow_succ]
      show ((θ.symm.trans (Ψ.trans θ)) ^ k) (θ (Ψ (θ.symm z))) = θ ((Ψ ^ k) (Ψ (θ.symm z)))
      rw [ih, θ.symm_apply_apply]
  exact Homeomorph.ext fun z => by
    rw [hpow, hΨ]
    exact θ.apply_symm_apply z

end FatGraph

end Surface

end
