/-
The value of a collared framing of a multicurve in the section.
-/
import Canon.Lemmas.Skein.RelFibred.LinkValue
import Canon.Lemmas.Skein.RelFibred.ShadowMulticurve
import Canon.Lemmas.Skein.RelFibred.ThinRegular
import Canon.Lemmas.Skein.RelFibred.Turn

/-!
# The value of a framing of a multicurve in the section

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary, with framed points in standard position.  A relative framed link with a
collared parametrisation has a value in the module of link diagrams of the marked surface
(`Skein.RelFibred.IsRelLinkValue`).  When the centre lines of the link lie in the section, over a
subset `C` of the surface, the value is a power of `-A³` times the class of any link diagram
whose curves are `C`.

The bands are turned about their centre lines, through a smooth family of collared parametrised
links, until the link is a regular relative band germ; the thin germs of the turned link are then
regular, so its value is the value read off its own position, and a diagram whose curves are the
shadows of the centre lines, which do not cross, is the shadow diagram of the turned link.

## Main results

* `Skein.RelFibred.IsRelLinkValue.exists_zpow_smul_of_framing`: the value of a collared framing
  of a multicurve in the section is a power of `-A³` times the class of the multicurve.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}
  [T2Space W] [T2Space F]

/-- **The value of a collared framing of a multicurve in the section.**  Let `p : W → F` be
smoothly fibred with a section `s`, with framed points in standard position, and let `b`, `a`
parametrise a relative framed link with collared rectangles whose centre lines are the part of
the section over a subset `C` of the surface.  Then the value of the link is a power of `-A³`
times the class of any link diagram whose curves are `C`. -/
theorem IsRelLinkValue.exists_zpow_smul_of_framing
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {C : Set F} {δ : ℝ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a)
    (hc : IsCollared s χ δ a)
    (hcore : s '' C = {x | (∃ i σ, b i (σ, 0) = x) ∨ ∃ j σ, 0 ≤ σ ∧ σ ≤ 1 ∧ a j (σ, 0) = x})
    {D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hD : D.carrier = C)
    {x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx : IsRelLinkValue I R A T o p s ξ χ (bandSet b ∪ arcSet a) x) :
    ∃ m : ℤ, x = (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk T R A D := by
  have hsec : ∀ y ∈ relCoreSet b a, s (p y) = y := by
    intro y hy
    rw [relCoreSet, ← hcore] at hy
    obtain ⟨z, -, rfl⟩ := hy
    rw [hps.proj_section]
  obtain ⟨b', a', hfam, hcol', hb0, ha0, hb1, ha1, hreg⟩ :=
    exists_isRelFamily_isRegularGermOn hp hps hst h hc hsec
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the value at the two ends of the family
  have hx0 : IsParamValue R A T o p χ (b' 0) (a' 0) x := by
    rw [hb0, ha0]
    exact hx n m b a δ h hc rfl
  obtain ⟨x₁, hx1⟩ := exists_isParamValue (R := R) (A := A) (T := T) hp hps hst hT
    (hfam.2.2 1 h11) (hcol' 1 h11)
  obtain rfl : x = x₁ := hfam.isParamValue_eq hp hps hst hT hcol' hx0 hx1
  -- the centre lines at the time one
  have hcore1 : relCoreSet (b' 1) (a' 1) = relCoreSet b a := by
    ext y
    simp only [relCoreSet, mem_ofPred_eq, hb1]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, σ, h0, h1, rfl⟩
      exact ⟨j, σ, h0, h1, (ha1 j σ ⟨h0, h1⟩).symm⟩
    · rintro ⟨j, σ, h0, h1, rfl⟩
      exact ⟨j, σ, h0, h1, ha1 j σ ⟨h0, h1⟩⟩
  have hrel1 : IsRelBandGerm I s χ (δ / 4) (b' 1) (a' 1) :=
    (hfam.2.2 1 h11).isRelBandGerm hst (hcol' 1 h11)
  have hinjOn : InjOn p (relCoreSet (b' 1) (a' 1)) := by
    rw [hcore1]
    intro y hy y' hy' hyy
    rw [← hsec y hy, ← hsec y' hy', hyy]
  have hinj : ∀ x y, ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) y,
      p (relGerm (b' 1) (a' 1) x (σ, 0)) = p (relGerm (b' 1) (a' 1) y (σ', 0)) →
      SameParam (relPer n m) x y σ σ' := fun x y σ hσ σ' hσ' hh =>
    hrel1.sameParam_of_injOn hinjOn hσ hσ' hh
  -- the thin germs are regular, so the value is read off the position itself
  obtain ⟨δ₁, hδ₁, -, hthin⟩ := exists_isRegularGerm_thinGerm hp hps hst (hfam.2.2 1 h11)
    (hcol' 1 h11) hreg hinj
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hval⟩ := hx1
  obtain ⟨w₀, hw₀, hw₀', hthin'⟩ := hthin (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_left _ _⟩
  have hv := hval (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_right _ _⟩ (min w₀ w₂)
    ⟨lt_min hw₀ hw₂, min_le_right _ _⟩ ((min_le_left _ _).trans hw₀')
    (fun _ => Diffeomorph.refl I W ∞) contMDiff_snd (fun _ => rfl) (fun _ _ _ => rfl)
    (hthin' (min w₀ w₂) ⟨lt_min hw₀ hw₂, min_le_left _ _⟩)
  obtain ⟨D', z, hD', -, rfl⟩ := hv
  -- the given diagram is a shadow diagram of the centre lines
  have hDs : IsShadowDiagramOn o p (fun x σ => relGerm (b' 1) (a' 1) x (σ, 0)) (relPer n m) D := by
    refine ⟨?_, fun e ψ _ x y σ hσ σ' hσ' hxy _ hne => absurd (hinj x y σ hσ σ' hσ' hxy) hne⟩
    rw [hD]
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · intro hy
      have hmem : s y ∈ relCoreSet (b' 1) (a' 1) := by
        rw [hcore1, relCoreSet, ← hcore]
        exact mem_image_of_mem s hy
      obtain ⟨x, σ, hσ, hxσ⟩ := mem_relCoreSet_iff.1 hmem
      exact ⟨x, σ, hσ, by rw [hxσ, hps.proj_section]⟩
    · rintro ⟨x, σ, hσ, rfl⟩
      have hmem : relGerm (b' 1) (a' 1) x (σ, 0) ∈ relCoreSet b a :=
        hcore1 ▸ mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩
      rw [relCoreSet, ← hcore] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      rw [← hyx, hps.proj_section]
      exact hy
  obtain rfl : D' = D := IsShadowDiagramOn.unique hp hps hst hrel1 hreg.1 hD' hDs
  exact ⟨z / 2, rfl⟩

end Skein.RelFibred
