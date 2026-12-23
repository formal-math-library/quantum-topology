/-
A separating circle of the pair off a framed circle puts the curve about a core.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent

/-!
# The immediate closed cases

The circle of a framed disc that misses a separating circle of the pair lies in one part of the
level at that circle. An isotopy carries the curve off that part, and so off the framed disc,
about a core. This is the case of a dividing disc off the separating circle of `E'`, and that of
a bottom disc off the separating circle of `E`.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.liesAboutCore_of_disjoint_top`: the second disjoint case
  of the descent.
* `Manifold3.SeifertIsotopy.LevelBlocks.liesAboutCore_of_disjoint_crossed`: the first, for a
  crossed pair.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {L A A' E E' γ : Set M}

/-- A connected piece of the level that passes a separating circle lies about a core once one of
two framed discs misses that circle. -/
theorem liesAboutCore_of_disjoint_separating (X : LevelBlocks o L A A') {D F G S : Set M}
    (hX : X.IsFramed D F) (hG : G = D ∨ G = F) (hdisj : Disjoint (G ∩ L) (S ∩ L))
    (hsep : ¬IsPreconnected (L \ S)) (hS : IsPassable L S γ) (hγL : γ ⊆ L) (hc : IsCompact γ)
    (hp : IsPreconnected γ) : X.LiesAboutCore γ := by
  have hround : ∀ K ⊆ L, IsCompact K → IsPreconnected K → Disjoint K G → X.LiesAboutCore K :=
    fun K hK hKc hKp h => hX.2.2.2 K hK hKc hKp <| by
      rcases hG with rfl | rfl
      exacts [.inl h, .inr h]
  by_cases hoff : Disjoint γ G
  · exact hround γ hγL hc hp hoff
  obtain ⟨x, hxγ, hxG⟩ := not_disjoint_iff.1 hoff
  obtain ⟨c, hcemb, hcr⟩ : Surface.IsSimpleClosedCurve (G ∩ L) := by
    rcases hG with rfl | rfl
    exacts [hX.1.1.1.1.isSimpleClosedCurve_inter, hX.2.1.1.1.1.isSimpleClosedCurve_inter]
  have hsub : G ∩ L ⊆ connectedComponentIn (L \ S) x :=
    (hcr ▸ isPreconnected_range hcemb.continuous).subset_connectedComponentIn ⟨hxG, hγL hxγ⟩
      fun y hy => ⟨hy.2, fun hyS => disjoint_left.1 hdisj hy ⟨hyS, hy.2⟩⟩
  obtain ⟨k, hk, hkL, hkd⟩ := hS hsep x hxγ
  have hkG : Disjoint (k '' γ) G := disjoint_left.2 fun y hy hyG =>
    disjoint_left.1 hkd hy (hsub ⟨hyG, hkL hy⟩)
  obtain ⟨h, hh, j, r, hr, hsub'⟩ := hround _ hkL (hc.image k.continuous)
    (hp.image _ k.continuous.continuousOn) hkG
  exact ⟨h * k, by simpa using hh.mul hk, j, r, hr, by
    rw [show ⇑(h * k) = ⇑h ∘ ⇑k from rfl, image_comp]
    exact hsub'⟩

variable (X : LevelBlocks o L A A') {D F : Set M}

/-- **A dividing disc off the separating circle of the pair** puts the curve about a core. -/
theorem liesAboutCore_of_disjoint_top (hp : IsPairCurve L A A' E E' γ) (hX : X.IsFramed D F)
    (hv : IsVerticalPair L E E') (hdisj : Disjoint (F ∩ L) (E' ∩ L)) : X.LiesAboutCore γ := by
  obtain ⟨-, hγL, -, -, -, ⟨g, -, rfl, -⟩, -, hpass⟩ := hp
  exact X.liesAboutCore_of_disjoint_separating hX (.inr rfl) hdisj hv.2.1 hpass hγL
    (isCompact_range g.continuous) (isPreconnected_range g.continuous)

/-- **A bottom disc off the separating circle of a crossed pair** puts the curve about a core. -/
theorem liesAboutCore_of_disjoint_crossed (hp : IsPairCurve L A A' E E' γ) (hX : X.IsFramed D F)
    (hv : IsVerticalPair L E' E) (hdisj : Disjoint (D ∩ L) (E ∩ L)) : X.LiesAboutCore γ := by
  obtain ⟨-, hγL, -, -, -, ⟨g, -, rfl, -⟩, hpass, -⟩ := hp
  exact X.liesAboutCore_of_disjoint_separating hX (.inl rfl) hdisj hv.2.1 hpass hγL
    (isCompact_range g.continuous) (isPreconnected_range g.continuous)

end Manifold3.SeifertIsotopy.LevelBlocks

end
