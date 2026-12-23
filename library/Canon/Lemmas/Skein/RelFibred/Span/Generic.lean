/-
Every relative framed link over a surface has the class of a good parametrisation.
-/
import Canon.Lemmas.Skein.RelFibred.CollaredForm
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.ThinBack
import Canon.Lemmas.Skein.RelFibred.Span.FiniteCrossings
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred

/-!
# General position of a relative framed link

Let `p : W → F` be a bundle of intervals with zero section `s` over a surface with boundary and
let the framed points be in standard position, with charts so small that the zero section over
the domain of each of them lies in the domain of one chart of `W`.  Every relative framed link
has, in the relative skein module, the class of a link with a good parametrisation
(`Skein.RelFibred.IsGenericParam`): collared, clean over the zone of its collars, with regular
shadows of the centre lines which have finitely many crossings.

The link is first joined to a collared one (`Skein.RelFibred.exists_family_isCollared`), which
is then moved into general position by diffeomorphisms which fix the collars
(`Skein.RelFibred.exists_diffeomorph_family_isRegularGerm_thinGerm`); the regularity of the thin
germ gives the regularity of the shadows of the centre lines
(`Skein.RelFibred.isRegularGermOn_of_isRegularGerm_thinGerm`), and regular shadows of a clean
link have finitely many crossings (`Skein.RelFibred.IsRelBandGerm.finite_shadowCrossings`).

## Main results

* `Skein.RelFibred.exists_isGenericParam`: every relative framed link has the class of a good
  parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {R : Type*} [CommRing R] {A : Rˣ}

/-- **Every relative framed link has the class of a good parametrisation.**  Let `p : W → F` be
a bundle of intervals with zero section `s` over a surface with boundary, and let the framed
points be in standard position, with charts so small that the zero section over the domain of
each of them lies in the domain of one chart of `W`.  Then every relative framed link has, in
the relative skein module, the class of a link with a parametrisation which is collared, clean
over the zone of its collars, and whose centre lines have regular shadows with finitely many
crossings. -/
theorem exists_isGenericParam (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) {L : Set W}
    (hL : Directed.IsRelLink I univ ξ L) :
    ∃ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsGenericParam o p s ξ χ δ b a ∧
      Directed.RelSkeinModule.mk o univ ξ R A L =
        Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) := by
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hps : IsSectioned I (𝓡∂ 2) p s := hE.isSectioned
  obtain ⟨n, m, b, a, hpar, rfl⟩ := hL
  -- collars
  obtain ⟨δ₀, a₁, hfam, ha₁, hcol⟩ := exists_family_isCollared hE hξ hst hsrc hpar
  have hpar₁ : IsRelLinkParam I univ ξ b (a₁ 1) := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hiso₁ : Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet a)
      (bandSet b ∪ arcSet (a₁ 1)) := by
    have h := hfam.relBandIsotopic
    rwa [arcSet_congr ha₁] at h
  -- general position
  obtain ⟨δ, w, Ψ, hδ, -, hw, -, hΨ, hΨ0, -, ⟨C, -, hCint, hCsupp⟩, hj⟩ :=
    exists_diffeomorph_family_isRegularGerm_thinGerm hp hps hst (ι := Unit) (n := fun _ => n)
      (m := fun _ => m) (b := fun _ => b) (a := fun _ => a₁ 1) hcol.1 (fun _ => hpar₁)
      fun _ => hcol
  obtain ⟨hpar₂, hcol₂, hclean₂, hthin⟩ := hj ()
  have hba := hpar₂.isRelBandGerm hst hcol₂
  have hreg := isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw hba hclean₂ hthin
  -- the class
  have hiso₂ : Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet (a₁ 1))
      (Ψ 1 '' (bandSet b ∪ arcSet (a₁ 1))) :=
    Directed.IsRelLink.relBandIsotopic_image_of_fixing
      (Z := Cᶜ) ⟨n, m, b, a₁ 1, hpar₁, rfl⟩ Ψ hΨ hΨ0
      (fun u x hx => by
        by_contra hne
        exact hx (hCsupp u x hne))
      (by simp)
      fun x hx hxC => (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hCint x hxC) hx
  rw [image_union, ← bandSet_comp, ← arcSet_map] at hiso₂
  exact ⟨δ, n, m, _, _, ⟨hpar₂, hcol₂, hclean₂, hreg.1,
      hba.finite_shadowCrossings hp hps hst hclean₂ hreg.1⟩,
    (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hiso₁).trans
      (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hiso₂)⟩

end Skein.RelFibred
