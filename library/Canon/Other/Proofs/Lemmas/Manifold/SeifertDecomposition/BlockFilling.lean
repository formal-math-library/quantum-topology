import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SurgeredPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.InnerFilling

/-!
# The filling of a block

If the tubes of a block lie in it as copies of tubes in the standard solid torus, a filling of
these lies in the filling of the whole exterior as a filled block.

## Main results

* `Canon.IsBlockTubes.exists_isBlockFilling`.
-/

noncomputable section

open Set Metric Topology

namespace Canon.IsBlockTubes

variable {κ ι κ' : Type*} [Finite ι] [Finite κ'] {c : κ → ℂ} {ρ R : ℝ}
  {T : ι → SolidTorus → SphereThree} {o : ι} {block : {x // x ≠ o} → κ} {N P : Type*}
  [TopologicalSpace N] [T2Space N] [TopologicalSpace P] {j : tubeExterior T → N}
  {h : ι → SolidTorus → N}

/-- A filling of the tubes of a block in the solid torus gives the filling of the block. -/
theorem exists_isBlockFilling (H : IsBlockTubes c ρ R T o block) {s : ι → Slope}
    (hf : IsDehnFillingBy H.family.boundaryTorus s j h) {b : κ}
    (hc : closedBall (c b) (2 * ρ) ⊆ ball 0 1) {em : κ' ↪ ι}
    (hem : ∀ k, ∃ hk : em k ≠ o, block ⟨em k, hk⟩ = b)
    (hsurj : ∀ x : {x // x ≠ o}, block x = b → x.1 ∈ range em) {χ : κ' → SolidTorus → SolidTorus}
    {hχ : IsTubeFamily χ} (hin : ∀ k, T (em k) = blockPoint (c b) ρ ∘ χ k)
    {j₀ : tubeExterior χ → P} {h₀ : κ' → SolidTorus → P}
    (hg : IsDehnFillingBy hχ.boundaryTorus (s ∘ em) j₀ h₀) {φ : Torus → P}
    (hφ : ∀ t, ∃ hm, j₀ ⟨SolidTorus.boundaryMap t, hm⟩ = φ t) :
    ∃ F : P → N, IsBlockFilling c ρ block j h b φ F := by
  have hτ := isTube_blockPoint H.radius_pos hc
  have hout : ∀ i ∉ range em, Disjoint (range (T i)) (range (blockPoint (c b) ρ)) := by
    intro i hi
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    rcases eq_or_ne i o with rfl | hio
    · exact H.outer_ne_blockPoint p b q e.symm
    · obtain ⟨r, -, hr⟩ := H.mem_block ⟨i, hio⟩ p
      exact hi (hsurj ⟨i, hio⟩ (H.eq_of_blockPoint_eq (e.trans hr)).1.symm)
  obtain ⟨F, hF, hFj, -, hFr⟩ := hf.exists_inner_map hτ hin hout hg
  refine ⟨F, hF, fun t => ?_, hFr.trans (congrArg (j '' (Subtype.val ⁻¹' range _) ∪ ·) ?_)⟩
  · obtain ⟨hm, e⟩ := hφ t
    exact ⟨_, e ▸ hFj _⟩
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hy⟩
      obtain ⟨hk, hb⟩ := hem k
      exact ⟨⟨_, hk⟩, hb, hy⟩
    · rintro ⟨x, hx, hy⟩
      obtain ⟨k, hk⟩ := hsurj x hx
      exact ⟨k, hk ▸ hy⟩

end Canon.IsBlockTubes

end
