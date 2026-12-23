/-
Blocks on a middle level turned upside down.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Flip
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent

/-!
# Blocks turned upside down on a level

If every residue is a unit, blocks on a level have others on it with the two sides exchanged, a
unit bottom and round tori isotopic to theirs.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_flip`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

open SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' : Set M}

/-- **Blocks turned upside down**, where every residue is a unit. -/
theorem exists_flip (X : LevelBlocks o L A A') (hX : X.HasUnitBottom)
    (hall : ∀ j, HasUnitResidue X.β X.b j) :
    ∃ Y : LevelBlocks o L A' A, Y.HasUnitBottom ∧ ∀ γ, Y.LiesAboutCore γ → X.LiesAboutCore γ := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, X.α 2 + n * X.β 2 = 1 ∨ X.α 2 + n * X.β 2 = -1 := by
    have hd := X.blocks.det 2
    rcases hall 2 with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨X.α 2 * q - X.a 2, Or.inl (by linear_combination hd - X.α 2 * hq)⟩
    · exact ⟨X.a 2 - X.α 2 * q, Or.inr (by linear_combination -hd + X.α 2 * hq)⟩
  obtain ⟨α', a', B', ε', hB', hε', hg', k, hk, hkA', hkA, hround⟩ :=
    X.blocks.exists_flipped X.isSweep X.small.1 X.small.2 X.mem hn
  set f : M ≃ₜ M := X.map * k with hf
  have hfA' : f '' (B'.height ε' ⁻¹' Iic midValue) = A' := by
    rw [hf, show ⇑(X.map * k) = X.map ∘ k from rfl, image_comp, hkA', X.image_top]
  have hfA : f '' (B'.height ε' ⁻¹' Ici midValue) = A := by
    rw [hf, show ⇑(X.map * k) = X.map ∘ k from rfl, image_comp, hkA, X.image_bottom]
  have hL : f '' (B'.height ε' ⁻¹' {midValue}) = L := by
    have h1 : ∀ v : ℝ, Iic v ∩ Ici v = {v} := fun v => by
      rw [inter_comm, Ici_inter_Iic, Icc_self]
    refine Eq.trans ?_ X.image_level
    rw [← h1 midValue, ← h1 X.t, preimage_inter, preimage_inter, image_inter f.injective,
      image_inter X.map.injective, hfA', hfA, X.image_bottom, X.image_top, inter_comm]
  have hmem : midValue ∈ Ioo (Sweep.lowSaddle ε') (Sweep.highSaddle ε') := by
    simp only [Sweep.lowSaddle, Sweep.highSaddle, midValue, mem_Ioo]
    constructor <;> linarith [hB'.pos]
  refine ⟨⟨α', _, a', _, B', ε', midValue, f, fun j => X.two_le _, hB', ⟨hε', hg'⟩, hmem,
    X.isotopic.mul_one hk, hL, hfA', hfA⟩, ⟨fun j _ => ?_, fun i j hi hj => ?_⟩,
    fun γ ⟨h, hh, j, r, hr, hγ⟩ => ?_⟩
  · simpa [HasUnitResidue] using hall 1
  · exact (Equiv.swap (0 : Fin 3) 1).injective (hX.2 _ _ hi hj)
  · obtain ⟨g, hg, r', hr', hgr⟩ := hround j r hr
    refine ⟨X.map * g * f⁻¹ * h,
      ((X.isotopic.mul_one hg).mul_one (X.isotopic.mul_one hk).inv_one).mul_one hh,
      Equiv.swap (0 : Fin 3) 1 j, r', hr', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hγ (mem_image_of_mem h hx)
    refine ⟨g y, hgr (mem_image_of_mem g hy), ?_⟩
    show X.map (g y) = X.map (g (f.symm (h x)))
    rw [← hyx, f.symm_apply_apply]

end Manifold3.SeifertIsotopy.LevelBlocks

end
