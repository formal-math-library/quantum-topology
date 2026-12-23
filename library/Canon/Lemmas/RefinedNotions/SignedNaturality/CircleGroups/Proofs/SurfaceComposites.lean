/-
Composites of changes of circles over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides

/-!
# Composites over marked surfaces

Over a marked surface changes of the lower and of the upper circles compose, and they commute with
each other, on the generators of the multi-diagram itself.

## Main results

* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.comp_eq`: two changes of the upper circles.
* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.comp_eq`: two changes of the lower circles.
* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.comm`: a change of the lower and one of the upper
  circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {Δ : MultiAnalyticData M} {i j l o : Fin N}
  {W : C(M.Surface, Circle)} {T U U' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  (H : IsSideSetting M m .hat U U' S) {X : MarkedSurface M.Surface}
  {P Q R V : MarkedPath (M := M) X} {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l}
  {hlo : l ≠ o} {hjo : j ≠ o}
include H

/-- **Two changes of the upper circles** over a marked surface are one change. -/
theorem IsSurfaceUpperHom.comp_eq (hi : i ∈ U) (hj : j ∈ U') (hl : l ∈ U') (ho : o ∈ U')
    (hjT : j ∉ T) (hlT : l ∉ T) (hoT : o ∉ T) (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    (hQ : (markedMultiData X Δ).IsRegularPath 3 i l hil Q)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i o hio R)
    {φ : (surfaceComplex (M.pair i j hij) W m (S i j) P).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) Q).group}
    {ψ : (surfaceComplex (M.pair i l hil) W m (S i l) Q).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) R).group}
    {χ : (surfaceComplex (M.pair i j hij) W m (S i j) P).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil (S i j) (S i l) Δ P Q φ)
    (hψ : IsSurfaceUpperHom W T m hil hlo hio (S i l) (S i o) Δ Q R ψ)
    (hχ : IsSurfaceUpperHom W T m hij hjo hio (S i j) (S i o) Δ P R χ) : φ ≫ ψ = χ := by
  obtain ⟨φ₀, h, _, hφ, e⟩ := hφ
  obtain ⟨ψ₀, _, k, hψ, e'⟩ := hψ
  obtain ⟨χ₀, _, _, hχ, e''⟩ := hχ
  have hc := injective_curve (markedMulti M X)
  have a := comp_upper_of_isSideSetting (H.marked X) hi hj hl ho (mt hc.mem_set_image.1 hjT)
    (mt hc.mem_set_image.1 hlT) (mt hc.mem_set_image.1 hoT) hP hQ hR hφ hψ hχ
  have := k.mono_hom
  exact (cancel_mono (ClassComplex.hom _ k.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨e'⟩).w.trans
    ((congrArg (ClassComplex.hom _ h.isMap ≫ ·) a).trans e''.symm))

/-- **Two changes of the lower circles** over a marked surface are one change. -/
theorem IsSurfaceLowerHom.comp_eq (hi : i ∈ U) (hj : j ∈ U) (hl : l ∈ U) (ho : o ∈ U')
    (hiT : i ∈ T) (hjT : j ∈ T) (hlT : l ∈ T) (hP : (markedMultiData X Δ).IsRegularPath 3 l o hlo P)
    (hQ : (markedMultiData X Δ).IsRegularPath 3 j o hjo Q)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i o hio R)
    {φ : (surfaceComplex (M.pair l o hlo) W m (S l o) P).group ⟶
      (surfaceComplex (M.pair j o hjo) W m (S j o) Q).group}
    {ψ : (surfaceComplex (M.pair j o hjo) W m (S j o) Q).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) R).group}
    {χ : (surfaceComplex (M.pair l o hlo) W m (S l o) P).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) R).group}
    (hφ : IsSurfaceLowerHom W T m hjl hlo hjo (S l o) (S j o) Δ P Q φ)
    (hψ : IsSurfaceLowerHom W T m hij hjo hio (S j o) (S i o) Δ Q R ψ)
    (hχ : IsSurfaceLowerHom W T m hil hlo hio (S l o) (S i o) Δ P R χ) : φ ≫ ψ = χ := by
  obtain ⟨φ₀, h, _, hφ, e⟩ := hφ
  obtain ⟨ψ₀, _, k, hψ, e'⟩ := hψ
  obtain ⟨χ₀, _, _, hχ, e''⟩ := hχ
  have a := comp_lower_of_isSideSetting (H.marked X) hi hj hl ho (mem_image_of_mem _ hiT)
    (mem_image_of_mem _ hjT) (mem_image_of_mem _ hlT) hP hQ hR hφ hψ hχ
  have := k.mono_hom
  exact (cancel_mono (ClassComplex.hom _ k.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨e'⟩).w.trans
    ((congrArg (ClassComplex.hom _ h.isMap ≫ ·) a).trans e''.symm))

/-- **Changes of the lower circles commute with changes of the upper ones** over a marked
surface. -/
theorem IsSurfaceLowerHom.comm (hi : i ∈ U) (hj : j ∈ U) (hl : l ∈ U') (ho : o ∈ U') (hiT : i ∈ T)
    (hjT : j ∈ T) (hlT : l ∉ T) (hoT : o ∉ T) (hP : (markedMultiData X Δ).IsRegularPath 3 j l hjl P)
    (hQ : (markedMultiData X Δ).IsRegularPath 3 i l hil Q)
    (hR : (markedMultiData X Δ).IsRegularPath 3 j o hjo R)
    (hV : (markedMultiData X Δ).IsRegularPath 3 i o hio V)
    {φ : (surfaceComplex (M.pair j l hjl) W m (S j l) P).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) Q).group}
    {φ' : (surfaceComplex (M.pair j o hjo) W m (S j o) R).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) V).group}
    {ψ : (surfaceComplex (M.pair j l hjl) W m (S j l) P).group ⟶
      (surfaceComplex (M.pair j o hjo) W m (S j o) R).group}
    {ψ' : (surfaceComplex (M.pair i l hil) W m (S i l) Q).group ⟶
      (surfaceComplex (M.pair i o hio) W m (S i o) V).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil (S j l) (S i l) Δ P Q φ)
    (hφ' : IsSurfaceLowerHom W T m hij hjo hio (S j o) (S i o) Δ R V φ')
    (hψ : IsSurfaceUpperHom W T m hjl hlo hjo (S j l) (S j o) Δ P R ψ)
    (hψ' : IsSurfaceUpperHom W T m hil hlo hio (S i l) (S i o) Δ Q V ψ') :
    φ ≫ ψ' = ψ ≫ φ' := by
  obtain ⟨φ₀, k, _, hφ, e⟩ := hφ
  obtain ⟨φ₁, _, _, hφ', e'⟩ := hφ'
  obtain ⟨ψ₀, _, _, hψ, f⟩ := hψ
  obtain ⟨ψ₁, _, h, hψ', f'⟩ := hψ'
  have hc := injective_curve (markedMulti M X)
  have a := comm_of_isSideSetting (H.marked X) hi hj hl ho (mem_image_of_mem _ hiT)
    (mem_image_of_mem _ hjT) (mt hc.mem_set_image.1 hlT) (mt hc.mem_set_image.1 hoT) hP hQ hR hV hφ
    hφ' hψ hψ'
  have := h.mono_hom
  exact (cancel_mono (ClassComplex.hom _ h.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨f'⟩).w.trans
    ((congrArg (ClassComplex.hom _ k.isMap ≫ ·) a).trans (CommSq.horiz_comp ⟨f⟩ ⟨e'⟩).w.symm))

end RefinedNotions.SignedNaturality
