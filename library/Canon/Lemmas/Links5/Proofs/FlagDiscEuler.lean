/-
Surfaces of flags that are discs have Euler characteristic one.
-/
import Canon.Lemmas.Links5.Proofs.FlagDisc
import Canon.Lemmas.MarkedSurface.StateSum.GlueDiscs

/-!
# The Euler characteristic of a disc made of flags

Two copies of a disc, glued along the border, are a sphere, so a surface of flags that is a disc
with the border as its circle is connected and has Euler characteristic one.

## Main results

* `Links5.isConnected_and_eulerChar_of_homeomorph`.
-/

open Set Metric Topology
open FlagSurface NormalSurfaces.Knottedness StateCircles

namespace Links5

variable {Φ : Type} {r₀ r₁ r₂ : Equiv.Perm Φ}

/-- The flags of a sphere are connected and have Euler characteristic two. -/
theorem isConnected_and_eulerChar_of_sphere [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (e : FlagSpace ![r₀, r₁, r₂] ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsConnected r₀ r₁ r₂ ∧ eulerChar r₀ r₁ r₂ = 2 := by
  have := Fintype.ofFinite Φ
  obtain ⟨hc, hχ⟩ := (surfacePresentation h).nonempty_homeomorph_sphere_iff.1 ⟨e⟩
  refine ⟨fun x y => ?_, (eulerNumber_surfacePresentation h).symm.trans hχ⟩
  have hxy := hc.2 x y
  induction hxy with
  | refl => exact Setoid.refl' _ _
  | tail _ h ih =>
    obtain ⟨⟨x, (l : Fin 3)⟩, rfl, rfl⟩ := h
    refine Setoid.trans' _ ih ?_
    show FlagSurface.flagSetoid r₀ r₁ r₂ x (![r₀, r₁, r₂] (l + 2) x)
    generalize l + 2 = i
    fin_cases i
    exacts [flagSetoid_apply₀ r₀ r₁ r₂ x, flagSetoid_apply₁ r₀ r₁ r₂ x,
      flagSetoid_apply₂ r₀ r₁ r₂ x]

/-- **A disc is connected and has Euler characteristic one.** -/
theorem isConnected_and_eulerChar_of_homeomorph [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (e : FlagSpace ![r₀, r₁, r₂] ≃ₜ closedBall (0 : ℂ) 1)
    (he : ∀ p, ‖(e p : ℂ)‖ = 1 ↔ p ∈ border ![r₀, r₁, r₂]) :
    IsConnected r₀ r₁ r₂ ∧ eulerChar r₀ r₁ r₂ = 1 := by
  classical
  have hinj : ∀ c, Function.Injective (toDouble h c) := fun c p q e => by
    rw [← foldDouble_toDouble h c p, e, foldDouble_toDouble]
  have hborder : toDouble h true '' border ![r₀, r₁, r₂] =
      toDouble h false '' border ![r₀, r₁, r₂] :=
    image_congr fun p hp => ((toDouble_eq_toDouble_iff h p p).2 ⟨rfl, hp⟩).symm
  have hdisk : ∀ c, MarkedSurface.IsDisk (range (toDouble h c))
      (toDouble h false '' border ![r₀, r₁, r₂]) := fun c => by
    refine ⟨fun z => toDouble h c (e.symm z), (((continuous_toDouble h c).comp
      e.symm.continuous).isClosedEmbedding ((hinj c).comp e.symm.injective)).isEmbedding,
        e.symm.surjective.range_comp _, ?_⟩
    have : e.symm '' {z | ‖(z : ℂ)‖ = 1} = border ![r₀, r₁, r₂] := by
      ext p
      refine ⟨?_, fun hp => ⟨e p, (he p).2 hp, e.symm_apply_apply p⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact (he _).1 (by rwa [e.apply_symm_apply])
    show (toDouble h c ∘ e.symm) '' _ = _
    rw [image_comp, this]
    cases c
    · rfl
    · exact hborder
  obtain ⟨f⟩ := (hdisk false).nonempty_homeomorph_union_sphere (hdisk true) (by
    ext p
    constructor
    · rintro ⟨⟨p, rfl⟩, q, hq⟩
      exact ⟨p, ((toDouble_eq_toDouble_iff h p q).1 hq.symm).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, p, ((toDouble_eq_toDouble_iff h p p).2 ⟨rfl, hp⟩).symm⟩)
  have huniv : range (toDouble h false) ∪ range (toDouble h true) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨⟨x, _ | _⟩, z, rfl⟩ := FlagSpace.exists_point p
    exacts [.inl ⟨.point _ x z, rfl⟩, .inr ⟨.point _ x z, rfl⟩]
  obtain ⟨hc, hχ⟩ := isConnected_and_eulerChar_of_sphere h.isFlagSurface_double
    (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm)).trans f)
  refine ⟨fun x y => ?_, by rw [h.eulerChar_double] at hχ; omega⟩
  refine (flagSetoid_le (r := (FlagSurface.flagSetoid r₀ r₁ r₂).comap Prod.fst) (fun φ => ?_)
    (fun φ => ?_) (fun φ => ?_) : FlagSurface.flagSetoid _ _ _ ≤ _) (hc (x, false) (y, false))
  · exact flagSetoid_apply₀ r₀ r₁ r₂ φ.1
  · exact flagSetoid_apply₁ r₀ r₁ r₂ φ.1
  · have := flagSetoid_apply₂ r₀ r₁ r₂ φ.1
    rwa [← show (doubleSwap r₂ h.invol₂ φ).1 = r₂ φ.1 from fst_double h 2 φ] at this

end Links5
