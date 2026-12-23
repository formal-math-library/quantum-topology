/-
The blocks of the switch, with their bottom circle in the plane of a given frame.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Model
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Framed

/-!
# The model of the switch

Let a turn `d` make the gluing of a top part `i` a unit. The bottom has a unit residue where
possible, so other turns make its gluing a unit too, and then there are ready blocks on the level
with the ends `0` and `i` exchanged and round tori isotopic to the given ones. In the plane of a
frame carried from the standard one, their bottom circle is homotopic off the spots to a band
line of the part `i` with the winding `d`.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_model_bandLine`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

open SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' E E' D F : Set M}

/-- **The model of the switch**: ready blocks with the same cores whose framed bottom circle is,
in the plane of a given frame from the model, homotopic off the spots to a band line. -/
theorem exists_model_bandLine (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (Φ : LevelFrame L A A' D F X.α X.β) (hΦ : X.IsModelFrame Φ) {i : Fin 3} (hi : i ≠ 0) {d : ℤ}
    (hd : X.α i + X.β i * d = 1 ∨ X.α i + X.β i * d = -1) :
    ∃ (X' : LevelBlocks o L A A') (D₀ F₀ : Set M) (g₀ g₁ : ℝ → ℂ),
      X'.IsReady E E' ∧ X'.CoresIn X ∧ X'.IsFramed D₀ F₀ ∧
        (∀ s t, ∀ m n : ℤ, g₀ t = g₀ s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) ∧
        IsPeriodicHomotopy spots (X.β 0 + X.α 0 * Complex.I) g₀ g₁ ∧
        IsBandLine i d (X.β 0 + X.α 0 * Complex.I) g₁ ∧ D₀ ∩ L = range (Φ.chart ∘ g₀) := by
  -- the residue at `i`, hence that of the bottom, is a unit
  have hu : HasUnitResidue X.β X.b i := by
    have hdet := X.blocks.det i
    rcases hd with h | h
    · exact .inl ⟨X.a i + X.b i * d, by linear_combination hdet - X.b i * h⟩
    · exact .inr ⟨-(X.a i + X.b i * d), by linear_combination -hdet + X.b i * h⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, X.α 0 + n * X.β 0 = 1 ∨ X.α 0 + n * X.β 0 = -1 := by
    have hdet := X.blocks.det 0
    rcases hX.1.1 i hu with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨X.α 0 * q - X.a 0, Or.inl (by linear_combination hdet - X.α 0 * hq)⟩
    · exact ⟨X.a 0 - X.α 0 * q, Or.inr (by linear_combination -hdet + X.α 0 * hq)⟩
  obtain ⟨α', a', B', ε', hg', hB', hε', P, hP, hPlo, hPhi, hround, g₀, g₁, -, -, hspot, hinj,
      hhom, hband, hcircle⟩ :=
    X.blocks.exists_switched X.isSweep.pos X.small.1 X.small.2 hi hd (e := -n - d)
      (by rwa [show X.α 0 - (d + (-n - d)) * X.β 0 = X.α 0 + n * X.β 0 by ring])
  obtain ⟨k, hk, -, hkA, hkA', hchart⟩ := hΦ
  set f : M ≃ₜ M := k * P with hf
  have hfA : f '' (B'.height ε' ⁻¹' Iic midValue) = A := by
    rw [hf, show ⇑(k * P) = k ∘ P from rfl, image_comp, hPlo, hkA]
  have hfA' : f '' (B'.height ε' ⁻¹' Ici midValue) = A' := by
    rw [hf, show ⇑(k * P) = k ∘ P from rfl, image_comp, hPhi, hkA']
  have hfL : f '' (B'.height ε' ⁻¹' {midValue}) = L := by
    have h1 : ∀ v : ℝ, Iic v ∩ Ici v = {v} := fun v => by
      rw [inter_comm, Ici_inter_Iic, Icc_self]
    refine Eq.trans ?_ X.image_level
    rw [← h1 midValue, ← h1 X.t, preimage_inter, preimage_inter, image_inter f.injective,
      image_inter X.map.injective, hfA, hfA', X.image_bottom, X.image_top]
  have hmem : midValue ∈ Ioo (Sweep.lowSaddle ε') (Sweep.highSaddle ε') := by
    simp only [Sweep.lowSaddle, Sweep.highSaddle, midValue, mem_Ioo]
    constructor <;> linarith [hB'.pos]
  let X' : LevelBlocks o L A A' := ⟨α', _, a', _, B', ε', midValue, f, fun j => X.two_le _, hB',
    ⟨hε', hg'⟩, hmem, hk.mul_one hP, hfL, hfA, hfA'⟩
  refine ⟨X', f '' B'.bottomDisc hg', f '' B'.topDisc hg', g₀, g₁, ⟨⟨fun j _ => ?_, ?_⟩, ?_⟩, ?_,
    X'.isFramed_of_middle (hk.mul_one hP) hfL hfA hfA' (fun _ => rfl), hinj, hhom, hband, ?_⟩
  · simpa [X', HasUnitResidue] using hu
  · exact fun p q hp hq => (Equiv.swap (0 : Fin 3) i).injective (hX.1.2 _ _ hp hq)
  · exact hX.2.imp_right fun ⟨j, hj⟩ =>
      ⟨Equiv.swap 0 i j, by simpa [X', HasUnitResidue] using hj⟩
  · rintro γ ⟨h, hh, j, r, hr, hγ⟩
    obtain ⟨g, hg, r', hr', hgr⟩ := hround j r hr
    refine ⟨X.map * g * f⁻¹ * h,
      ((X.isotopic.mul_one hg).mul_one (hk.mul_one hP).inv_one).mul_one hh,
      Equiv.swap 0 i j, r', hr', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hγ (mem_image_of_mem h hx)
    have hyx' : f y = h x := hyx
    refine ⟨g y, hgr (mem_image_of_mem g hy), ?_⟩
    show X.map (g y) = X.map (g (f.symm (h x)))
    rw [← hyx', f.symm_apply_apply]
  · refine Eq.trans (congrArg (f '' B'.bottomDisc hg' ∩ ·) hfL.symm) ?_
    rw [← image_inter f.injective, hf, show ⇑(k * P) = k ∘ P from rfl, image_comp, hcircle,
      ← range_comp]
    exact congrArg range (funext fun t => (hchart _ (hspot t)).symm)

end Manifold3.SeifertIsotopy.LevelBlocks

end
