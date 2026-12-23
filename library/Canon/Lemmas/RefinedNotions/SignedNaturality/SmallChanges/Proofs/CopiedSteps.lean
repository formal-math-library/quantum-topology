/-
Copies of paths without low discs over biholomorphic marked surfaces are joined to them.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.HatDatum
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedPaths

/-!
# Copies of paths without low discs

Two marked surfaces may be biholomorphic over their markings.  A path over the one without low discs
has a copy over the other one, which has no low discs either.  The path and its copy are joined.

## Main results

* `RefinedNotions.SignedNaturality.HasNoLowHatDiscs.of_isCopy`: low discs.
* `RefinedNotions.SignedNaturality.HatDatum.isJoined_of_isCopy`: the path and its copy are joined.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k} {Z Z' : MarkedSurface D.Surface}
  {P : SurfacePath D Z} {P' : SurfacePath D Z'}

/-- **Copies of paths without low discs** have none. -/
theorem HasNoLowHatDiscs.of_isCopy [Fact (1 ≤ (3 : ℝ≥0∞))] (hP : HasNoLowHatDiscs S m Z P)
    (h : IsCopy P P') : HasNoLowHatDiscs S m Z' P' := by
  have key (x y : D.Generator) := exists_equiv_isCarriedClass
    (a := range ∘ (markedDiagram D Z).lower) (b := range ∘ (markedDiagram D Z).upper)
    (a' := range ∘ (markedDiagram D Z').lower) (b' := range ∘ (markedDiagram D Z').upper)
    (τ := Equiv.refl _) (ρ := Equiv.refl _) rfl h.holomorphic.1 h.holomorphic.2 h.intertwinesPaths
    (fun _ => range_map_comp _) (fun _ => range_map_comp _) (carries_markedGenerator x)
    (carries_markedGenerator y) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ φ μ hμ hi
    ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩, _, ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩, ψ, hψ, ⟨i, hi', j, hj, hz⟩, hle⟩ u hu
  obtain ⟨Φ, hΦ⟩ := key x y
  obtain ⟨Ψ, hΨ⟩ := key x₁ y₁
  obtain ⟨φ, rfl⟩ := Φ.surjective φ
  obtain ⟨ψ, rfl⟩ := Ψ.surjective ψ
  obtain ⟨v, hv, hconst, -⟩ := (hΦ φ).exists_disc u hu
  have hw : (markedDiagram D Z').w m = copyMap Z Z' ((markedDiagram D Z).w m) :=
    (copyMap_map (D.w m)).symm
  have hv' := hP _ (mem_image_of_mem _ (mem_image_of_mem _ hx)) _
    (mem_image_of_mem _ (mem_image_of_mem _ hy)) φ μ hμ (((hΦ φ).isMaslovIndex_iff μ).1 hi)
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hx₁), _,
      mem_image_of_mem _ (mem_image_of_mem _ hy₁), ψ,
      hψ.imp ((hΨ ψ).isMaslovIndex_iff 0).1 ((hΨ ψ).isMaslovIndex_iff 1).1,
      ⟨i, hi', j, hj, ((hΨ ψ).isClassMultiplicity_iff _ _).1 (hw ▸ hz)⟩, fun p hp k n hk hn =>
        hle (copyMap Z Z' p) (fun h' => hp ?_) k n (((hΦ φ).isClassMultiplicity_iff p k).2 hk)
          (((hΨ ψ).isClassMultiplicity_iff p n).2 hn)⟩ v hv
  · exact fun p => (hconst _ ⟨-Complex.I, by simp⟩ ((hv' _).trans (hv' _).symm)).trans
      (hu.2.1.1 _ rfl)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    refine mem_iUnion.2 ⟨k, ?_⟩
    have hr (c : Circle → D.Surface) (hc : copyMap Z Z' p ∈ range (Z'.map ∘ c)) :
        p ∈ range (Z.map ∘ c) := by
      rw [range_map_comp (Z := Z)] at hc
      exact (copyMap Z Z').injective.mem_set_image.1 hc
    exact hk.imp (hr _) (hr _)

/-- **Copies are joined.** -/
theorem HatDatum.isJoined_of_isCopy [Fact (1 ≤ (3 : ℝ≥0∞))] {A A' : AnalyticData D}
    (hA : (markedData Z A).IsPath P) (hA' : (markedData Z' A').IsPath P')
    (h₀ : HasNoLowHatDiscs S m Z P) (h : IsCopy P P') :
    IsJoined ⟨Z, A, P, hA, h₀⟩ ⟨Z', A', P', hA', h₀.of_isCopy h⟩ := by
  classical
  let F (W : {W : Σ Y : MarkedSurface D.Surface, SurfacePath D Y // IsCopy P W.2}) : HatDatum S m :=
    ⟨W.1.1, A, W.1.2, W.2.isPath hA, h₀.of_isCopy W.2⟩
  obtain ⟨φ, h₂, h₃⟩ : ∃ φ : ℝ → {W : Σ Y : MarkedSurface D.Surface, SurfacePath D Y //
      IsCopy P W.2}, φ 0 = ⟨⟨Z, P⟩, .refl P⟩ ∧ φ 1 = ⟨⟨Z', P'⟩, h⟩ :=
    ⟨fun t => if t ≤ 0 then ⟨⟨Z, P⟩, .refl P⟩ else ⟨⟨Z', P'⟩, h⟩, if_pos le_rfl,
      if_neg (not_le.2 one_pos)⟩
  have hstep : IsStep (F (φ 0)) (F (φ 1)) :=
    .curve _ A _ (fun t₀ => isContinuousCurve_of_isCopy A.toNearlySymmetricData.isOpen_nearDiagonal
      A.toNearlySymmetricData.diagonal_subset hA.1 (fun t => (φ (t₀ + t)).2) fun t s hs x hx v =>
        ((φ (t₀ + t)).2.isPath hA).2.1 s hs x (nearDiagonal_markedData _ A ▸ hx) v)
      (fun t => (φ t).2.isPath hA) 0 1 fun t _ => h₀.of_isCopy (φ t).2
  rw [h₂, h₃] at hstep
  exact (Relation.ReflTransGen.single hstep).tail (.data Z' A A' P' _ hA' _)

end RefinedNotions.SignedNaturality
