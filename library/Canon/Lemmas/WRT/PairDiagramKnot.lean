/-
Presentations of the 3-sphere, with either orientation, with a framed knot in it.
-/
import Canon.WRT.Pair
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.SphereLinkingMirror
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Skein.SphereBandFraming

/-!
# A framed knot in the 3-sphere

A presentation without surgery components of the 3-sphere with an orientation is carried to the
sphere by a diffeomorphism that takes the standard orientation to that one.  So with the standard
orientation it keeps the framing of a knot, and with the opposite one it turns it into its
opposite.

## Main results

* `WRT.IsPairDiagram.eq_sphereLinkingNumber`: a diagram of a knot, without surgery components,
  that presents `(S³, o)` with a link isotopic to the band of a tube has as framing the linking
  number of the tube.
* `WRT.IsPairDiagram.eq_neg_sphereLinkingNumber`: a diagram of a knot, without surgery
  components, that presents `(S³, -o)` with a link isotopic to the band of a tube has as framing
  the opposite of the linking number of the tube.
-/

open scoped Manifold ContDiff
open Metric Function

namespace WRT

/-- A diagram with one component, a link component, that presents the 3-sphere with an
orientation `oM` together with a framed link: the link is the image of the band of a tube, whose
linking number is the integer on the component, under a diffeomorphism of the sphere that carries
the standard orientation to `oM`. -/
theorem IsPairDiagram.exists_tube_of_card_component_eq_one {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {oM : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsPairDiagram D o f (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) oM Λ)
    (hcard : Fintype.card D.Component = 1) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves oM Φ ∧
        Λ = (T.mapDiffeo Φ).band (Embedding.refl (Fin 1)) ∧
        ∀ a, f a = (T.corePair 0).sphereLinkingNumber 0 1 := by
  obtain ⟨k, l, L, T₀, e, g, hfr, ⟨he, -, -, -, -, -, -, -, -, hf⟩, hc, ⟨h, hh, hsm, hor⟩, hg⟩ := hD
  have hk : k = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := he.2 (Fin.castAdd l (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin k))
    exact Bool.noConfusion ((hc b).2 ⟨_, hb⟩)
  subst hk
  have hl : l = 1 := by
    have := Fintype.card_of_bijective he
    rw [hcard, Fintype.card_fin] at this
    omega
  subst hl
  obtain ⟨h₀, hh₀⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (attachingMaps fun i : Fin 0 => T₀ (Fin.castAdd 1 i))
  rw [Set.iUnion_of_empty, Set.compl_empty, contMDiffOn_univ] at hsm
  have hgh : ∀ x, h (g x) = h₀ x := fun x => Subtype.ext ((hh x (by simp)).trans (hh₀ x).symm)
  have hgb : Bijective g := by
    rw [show g = h.symm ∘ h₀ from funext fun x => by simp [← hgh x]]
    exact h.symm.bijective.comp h₀.bijective
  have hpres : ∀ x, (Manifold.sphereOrientation 3).PreservesAt oM g x :=
    fun x => hor x (by simp)
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp) hsm hgb fun x =>
    ⟨Skein.injective_mfderiv_of_preservesAt (hpres x),
      Skein.surjective_mfderiv_of_preservesAt (hpres x)⟩
  have hband : Λ = (T₀.mapDiffeo Φ).band (Embedding.refl (Fin 1)) := by
    apply Skein.FramedLink.ext
    rw [hg]
    ext x
    simp only [Set.mem_image, Skein.bandSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨j, s, t, ht, rfl⟩, rfl⟩
      exact ⟨j, s, t, ht, by rw [Fin.natAdd_zero]; exact congrFun hΦ _⟩
    · rintro ⟨j, s, t, ht, rfl⟩
      exact ⟨_, ⟨j, s, t, ht, rfl⟩, by rw [Fin.natAdd_zero]; exact (congrFun hΦ _).symm⟩
  exact ⟨L.toLink, T₀, Φ, fun x => hΦ.symm ▸ hpres x, hband, fun a => by
    rw [hfr 0, hf a, show e a = 0 from Subsingleton.elim (α := Fin 1) _ _]⟩

/-- If a diagram with one component, a link component, presents the 3-sphere with its standard
orientation together with a framed link isotopic to the band of a tube `T`, then the integer on
the component is the linking number of the tube. -/
theorem IsPairDiagram.eq_sphereLinkingNumber {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hD : IsPairDiagram D o f (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) Λ)
    (hcard : Fintype.card D.Component = 1)
    (hΛ : Λ.IsotopicB (T.band (Embedding.refl (Fin 1)))) (a : D.Component) :
    f a = (T.corePair 0).sphereLinkingNumber 0 1 := by
  obtain ⟨K₀, T₀, Φ, hΦ, rfl, hf⟩ := hD.exists_tube_of_card_component_eq_one hcard
  have key := (T₀.mapDiffeo Φ).sphereLinkingNumber_corePair_eq_of_isotopicB_band T hΛ
  rw [show (T₀.mapDiffeo Φ).corePair 0 = (T₀.corePair 0).mapDiffeo Φ from
    Knot.Link.ext fun _ _ => rfl, Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ] at key
  rw [hf a, key]

/-- If a diagram with one component, a link component, presents the 3-sphere with the opposite of
its standard orientation together with a framed link isotopic to the band of a tube `T`, then the
integer on the component is the opposite of the linking number of the tube. -/
theorem IsPairDiagram.eq_neg_sphereLinkingNumber {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hD : IsPairDiagram D o f (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (-Manifold.sphereOrientation 3) Λ)
    (hcard : Fintype.card D.Component = 1)
    (hΛ : Λ.IsotopicB (T.band (Embedding.refl (Fin 1)))) (a : D.Component) :
    f a = -(T.corePair 0).sphereLinkingNumber 0 1 := by
  obtain ⟨K₀, T₀, Φ, hΦ, rfl, hf⟩ := hD.exists_tube_of_card_component_eq_one hcard
  have key := (T₀.mapDiffeo Φ).sphereLinkingNumber_corePair_eq_of_isotopicB_band T hΛ
  rw [show (T₀.mapDiffeo Φ).corePair 0 = (T₀.corePair 0).mapDiffeo Φ from
    Knot.Link.ext fun _ _ => rfl, Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses _ Φ hΦ] at key
  rw [hf a, ← key, neg_neg]

end WRT
