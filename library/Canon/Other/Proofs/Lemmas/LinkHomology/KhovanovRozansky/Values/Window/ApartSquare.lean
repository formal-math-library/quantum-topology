import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutInterchange
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Carried

/-!
# Maps over a disc go along maps at a hole apart

In a square of diagrams cut alike, two differing over the disc and two at one hole where the
pieces have a generator, a map over the disc followed by one at the hole is, up to a factor, the
map at the hole of the first diagram followed by the carried map over the disc.

## Main results

* `DiscCut.exists_holeMap`: the map of a generator at a hole;
* `DiscCut.exists_carriesMap_square`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

section Composite

variable {D₀ D₁ D₂ D₃ : LinkDiagram} {μ₀ : LinkMarking D₀} {μ₁ : LinkMarking D₁}
  {μ₂ : LinkMarking D₂} {μ₃ : LinkMarking D₃} {h₀ : ∀ x, 0 < μ₀.circleMarks x}
  {h₁ : ∀ x, 0 < μ₁.circleMarks x} {h₂ : ∀ x, 0 < μ₂.circleMarks x}
  {h₃ : ∀ x, 0 < μ₃.circleMarks x} {L : MarkingMatching μ₀ μ₁} {M : MarkingMatching μ₁ μ₃}
  {L' : MarkingMatching μ₂ μ₃} {M' : MarkingMatching μ₀ μ₂} {n : ℕ} {p p' u u' : ZMod 2}
  {q q' : ℤ} {f : μ₀.Chain →ₗ[ℚ] μ₁.Chain} {g : μ₁.Chain →ₗ[ℚ] μ₃.Chain}
  {f' : μ₂.Chain →ₗ[ℚ] μ₃.Chain} {g' : μ₀.Chain →ₗ[ℚ] μ₂.Chain}

/-- Two pairs of maps round a square that compose alike up to a factor induce composites that
agree up to the factor. -/
private theorem comp_eq_smul_of_square {ψ : GradedMap n D₀ D₁} {χ : GradedMap n D₁ D₃}
    {ψ' : GradedMap n D₂ D₃} {ω : GradedMap n D₀ D₂}
    (hf : (L.toReplacement h₀ h₁).IsChainMap n p q f)
    (hψ : (L.toReplacement h₀ h₁).Induces n q f ψ)
    (hg : (M.toReplacement h₁ h₃).IsChainMap n u q' g)
    (hχ : (M.toReplacement h₁ h₃).Induces n q' g χ)
    (hf' : (L'.toReplacement h₂ h₃).IsChainMap n p' q f')
    (hψ' : (L'.toReplacement h₂ h₃).Induces n q f' ψ')
    (hg' : (M'.toReplacement h₀ h₂).IsChainMap n u' q' g')
    (hω : (M'.toReplacement h₀ h₂).Induces n q' g' ω)
    (hp : resolutionParity D₀ + p = resolutionParity D₁)
    (hu : resolutionParity D₁ + u = resolutionParity D₃)
    (hp' : resolutionParity D₂ + p' = resolutionParity D₃)
    (hu' : resolutionParity D₀ + u' = resolutionParity D₂) {ε : ℚ}
    (h : g ∘ₗ f = ε • f' ∘ₗ g') :
    GradedMap.comp ψ χ = ε • GradedMap.comp ω ψ' := by
  have t := hχ.comp (L := L.toReplacement h₀ h₁) rfl hψ hg hf hp hu
  have t' := (hψ'.comp (L := M'.toReplacement h₀ h₂) rfl hω hf' hg' hu' hp').smul ε
  have c := hg.comp rfl hf
  erw [LinkMarking.castChain_rfl] at t t' c
  refine t.eq ⟨t'.1.trans (add_comm q' q), ?_⟩ c (by rw [← hu, ← hp, add_assoc])
  erw [← h, add_comm q'] at t'
  exact t'.2

/-- The component of a chain map does not see the parity. -/
private theorem component_congr {D D' : LinkDiagram} {N : DiagramMatching D D'} {b : ℕ}
    {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle N ν ν')
    {h : N.marking.Chain →ₗ[ℚ] N.marking'.Chain} {v v' : ZMod 2}
    (hh : N.IsOutsideLinear v 0 h) (hh' : N.IsOutsideLinear v' 0 h)
    (a : I.target.OuterMark →₀ ℕ) : I.component hh a = I.component hh' a :=
  LinearMap.ext fun _ => rfl

end Composite

namespace DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D₀ D₁ D₂ D₃ : LinkDiagram}
  {C₀ : DiscCut A D₀} {C₁ : DiscCut A D₁} {C₂ : DiscCut A D₂} {C₃ : DiscCut A D₃}
  {i : Fin (1 + N)} {n : ℕ} {d : ℤ}

/-- A generator at a hole gives a pure map there that is not null. -/
theorem exists_holeMap (o02 : C₀.SharesPiecesOff C₂ i)
    (hG : HasGenerator n (C₀.tangle i) (C₂.tangle i) d)
    (hp : resolutionParity D₂ - resolutionParity D₀ =
      (d : ZMod 2) + (C₀.tangle i).numCrossings + (C₂.tangle i).numCrossings) :
    ∃ g ω, (holeReplacement o02).IsChainMap n (resolutionParity D₂ - resolutionParity D₀)
        ((1 - n) * d) g ∧ (holeTangle o02).source.IsPure (holeTangle o02).target g ∧
      ¬ (holeReplacement o02).IsNullHomotopic n (resolutionParity D₂ - resolutionParity D₀)
        ((1 - n) * d) g ∧ (holeReplacement o02).Induces n ((1 - n) * d) g ω := by
  obtain ⟨g₀, hg₀, hn₀⟩ := (holeTangle o02).exists_isChainMap_not_isNullHomotopic hG
  rw [← hp] at hg₀ hn₀
  obtain ⟨ω, hω⟩ := hg₀.exists_induces (add_sub_cancel _ _)
  obtain ⟨g, hg, hgp, hgω, hnull⟩ :=
    (holeTangle o02).exists_isPure_induces hG hp rfl (add_sub_cancel _ _) hg₀ hω
  refine ⟨g, ω, hg, hgp, fun h => hn₀ ?_, hgω⟩
  have t := hnull.add h
  rwa [show g₀ - g + g = g₀ from LinearMap.ext fun v => by simp] at t

/-- **A pure map over the disc goes along maps at a hole apart.** -/
theorem exists_carriesMap_square (hi : i ≠ Fin.castAdd N 0) (h01 : C₀.SharesPieces C₁)
    (o02 : C₀.SharesPiecesOff C₂ i) (h23 : C₂.SharesPieces C₃) (o13 : C₁.SharesPiecesOff C₃ i)
    (hpar : resolutionParity D₃ - resolutionParity D₂ = resolutionParity D₁ - resolutionParity D₀)
    (hG : HasGenerator n (C₀.tangle i) (C₂.tangle i) d)
    (hp : resolutionParity D₂ - resolutionParity D₀ =
      (d : ZMod 2) + (C₀.tangle i).numCrossings + (C₂.tangle i).numCrossings)
    {g : (holeReplacement o02).marking.Chain →ₗ[ℚ] (holeReplacement o02).marking'.Chain}
    {ω : GradedMap n D₀ D₂}
    (hg : (holeReplacement o02).IsChainMap n (resolutionParity D₂ - resolutionParity D₀)
      ((1 - n) * d) g)
    (hgp : (holeTangle o02).source.IsPure (holeTangle o02).target g)
    (hg0 : ¬ (holeReplacement o02).IsNullHomotopic n (resolutionParity D₂ - resolutionParity D₀)
      ((1 - n) * d) g)
    (hω : (holeReplacement o02).Induces n ((1 - n) * d) g ω)
    {g' : (holeReplacement o13).marking.Chain →ₗ[ℚ] (holeReplacement o13).marking'.Chain}
    {χ : GradedMap n D₁ D₃}
    (hg' : (holeReplacement o13).IsChainMap n (resolutionParity D₃ - resolutionParity D₁)
      ((1 - n) * d) g')
    (hg'0 : ¬ (holeReplacement o13).IsNullHomotopic n (resolutionParity D₃ - resolutionParity D₁)
      ((1 - n) * d) g')
    (hχ : (holeReplacement o13).Induces n ((1 - n) * d) g' χ) {q : ℤ}
    {f : (replacement h01).marking.Chain →ₗ[ℚ] (replacement h01).marking'.Chain}
    {ψ : GradedMap n D₀ D₁} (hf : IsPureMap n q h01 f)
    (hψ : (replacement h01).Induces n q f ψ) :
    ∃ f₂ ψ₂, CarriesMap n h01 f h23 f₂ ∧ IsPureMap n q h23 f₂ ∧
      (replacement h23).Induces n q f₂ ψ₂ ∧
      (GradedMap.comp ψ χ).upToFactor = (GradedMap.comp ω ψ₂).upToFactor := by
  have hp' : resolutionParity D₃ - resolutionParity D₁ =
      resolutionParity D₂ - resolutionParity D₀ := by linear_combination hpar
  rw [hp'] at hg' hg'0
  obtain ⟨f₂, g₁, ⟨hf₂, hf₂p, -, -, hc⟩, ⟨hg₁, -, hg₁0⟩, ε, hε, hcomm⟩ :=
    exists_interchange hi h01 o02 h23 o13 hf.1 hf.2 hg hgp
  have hG' : HasGenerator n (C₁.tangle i) (C₃.tangle i) d := by
    rw [h01.tangle_eq hi, h23.tangle_eq hi]; exact hG
  have e : resolutionParity D₂ - resolutionParity D₀ =
      (d : ZMod 2) + (C₁.tangle i).numCrossings + (C₃.tangle i).numCrossings := by
    rw [h01.tangle_eq hi, h23.tangle_eq hi]; exact hp
  obtain ⟨r, hr⟩ := (holeTangle o13).exists_smul_sub_isNullHomotopic hG' (f := g') (f' := g₁)
    (e ▸ hg') (e ▸ hg'0) (e ▸ hg₁)
  rw [← e] at hr
  have hr0 : r ≠ 0 := fun h => hg0 <| hg₁0.1 <| by
    rwa [show g₁ - r • g' = g₁ from LinearMap.ext fun v => by simp [h]] at hr
  have hg₁χ : (holeReplacement o13).Induces n ((1 - n) * d) g₁ (r • χ) := by
    refine (hχ.smul r).congr (hg'.smul r) hg₁ ?_ (by rw [← hp']; exact add_sub_cancel _ _)
    have t := hr.smul (-1)
    rwa [show (-1 : ℚ) • (g₁ - r • g') = r • g' - g₁ from LinearMap.ext fun v => by simp] at t
  have hf₂' : IsPureMap n q h23 f₂ := ⟨by rw [hpar]; exact hf₂, hf₂p⟩
  obtain ⟨ψ₂, hψ₂⟩ := hf₂'.1.exists_induces (add_sub_cancel _ _)
  refine ⟨f₂, ψ₂, carriesMap_of_component ?_ ?_ hpar hf hf₂'
    ((heq_of_eq (component_congr _ hf₂'.1.1 hf₂.1 0)).trans (hc hf₂.1)), hf₂', hψ₂, ?_⟩
  · exact congrArg (Sigma.mk (β := fun b => VirtualTangleDiagram b) _) (o02.1 _ hi.symm)
  · exact congrArg (Sigma.mk (β := fun b => VirtualTangleDiagram b) _) (o13.1 _ hi.symm)
  have key : GradedMap.comp ψ (r • χ) = ε • GradedMap.comp ω ψ₂ :=
    comp_eq_smul_of_square hf.1 hψ hg₁ hg₁χ hf₂'.1 hψ₂ hg hω (add_sub_cancel _ _)
      (by rw [← hp']; exact add_sub_cancel _ _) (add_sub_cancel _ _) (add_sub_cancel _ _) hcomm
  have hχr : (r • χ).upToFactor = χ.upToFactor :=
    (GradedMap.upToFactor_eq_iff.2 ⟨r, hr0, rfl⟩).symm
  rw [GradedMap.upToFactor_comp ψ χ, ← hχr, ← GradedMap.upToFactor_comp, key]
  exact (GradedMap.upToFactor_eq_iff.2 ⟨ε, hε, rfl⟩).symm

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
