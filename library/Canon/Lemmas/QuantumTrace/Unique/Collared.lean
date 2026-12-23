/-
The collar normal form of the stated tangles of a triangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGermBasic
import Canon.Lemmas.QuantumTrace.Unique.BaryGermPush
import Canon.Lemmas.QuantumTrace.Unique.BaryGermSpeed
import Canon.Lemmas.QuantumTrace.Unique.BaryGermVertical
import Canon.Lemmas.QuantumTrace.Unique.BaryGermCollar
import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict
import Canon.Lemmas.QuantumTrace.Unique.TrianglePlane
import Canon.Lemmas.QuantumTrace.Unique.CollaredEmpty
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Collar normal form

Every stated tangle of a smooth triangulated surface with one face and no inner edge is
isotopic to a tangle whose rectangles are, near their ends, vertical bands of constant height
over pairwise different collar lines of the sides (`Skein.exists_isCollared`).

The tangle is replaced by the thin bands of its germ (`Skein.KRel.IsTangleGerm`), the arcs of
the germ are read in the barycentric coordinates of the triangle (`Skein.IsBaryGerm`), and four
families of germs bring them to the collared form: the ends are made transverse to the sides,
the cores are reparametrised to leave the sides at constant speed, the transversals near the
ends are made vertical, and the cores are moved onto pairwise different collar lines.  A family
of germs is an isotopy of its thin bands.

## Main statements

* `Skein.IsBaryGerm.exists_families_isCollaredGerm`: the four stages.
* `Skein.exists_isCollaredGerm_isotopicB`: the collar normal form in triangle coordinates.
* `Skein.exists_isCollared`: the collar normal form.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

open KRel Surface

variable {n m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

/-- **The four stages.**  A germ of arcs in barycentric coordinates is joined to a collared one
by four families of germs, each beginning where the one before it ends. -/
theorem IsBaryGerm.exists_families_isCollaredGerm (hZ : IsClosed Z) (hβ : IsBaryGerm Z β) :
    ∃ B₁ B₂ B₃ B₄ : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ,
      IsBaryGermFamily Z B₁ ∧ IsBaryGermFamily Z B₂ ∧ IsBaryGermFamily Z B₃ ∧
      IsBaryGermFamily Z B₄ ∧ B₁ 0 = β ∧ B₂ 0 = B₁ 1 ∧ B₃ 0 = B₂ 1 ∧ B₄ 0 = B₃ 1 ∧
      IsCollaredGerm (B₄ 1) := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨B₁, hB₁, h₁0, ht⟩ := hβ.exists_family_isTransverseEnds hZ
  obtain ⟨B₂, c, η, hB₂, h₂0, hu⟩ := (hB₁.2 1 h01).exists_family_isUniformEnds ht
  obtain ⟨B₃, η', hB₃, h₃0, hu', hv⟩ := (hB₂.2 1 h01).exists_family_isVerticalEnds hu
  obtain ⟨B₄, hB₄, h₄0, hcol⟩ := (hB₃.2 1 h01).exists_family_isCollaredGerm hZ hu' hv
  exact ⟨B₁, B₂, B₃, B₄, hB₁, hB₂, hB₃, hB₄, h₁0, h₂0, h₃0, h₄0, hcol⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)}

/-- **Collar normal form, in triangle coordinates.**  Every stated tangle of a surface with
triangle coordinates is isotopic to the thin bands of the closed bands of a germ and of a
collared germ of arcs in barycentric coordinates. -/
theorem exists_isCollaredGerm_isotopicB [T2Space S] (hP : IsTrianglePlane par pl)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (w : ℝ)
      (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (thinBand w c)
        (thinBand w fun j => baryUnco par ∘ β j)) (σ : Fin m → Bool → ℤˣ),
      0 < w ∧ IsCollaredGerm β ∧ T.IsotopicB (StatedTangle.ofParam hca σ) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hg := h.isTangleGerm_clampArc
  obtain ⟨β, hβ, hβa⟩ := hg.exists_isBaryGerm hP
  have hZ := isClosed_baryCores hP hg.closed
  obtain ⟨B₁, B₂, B₃, B₄, hB₁, hB₂, hB₃, hB₄, h₁0, h₂0, h₃0, h₄0, hcol⟩ :=
    hβ.exists_families_isCollaredGerm hZ
  -- the four families of germs of tangles, and their concatenation
  have k₁ := hB₁.isTangleGermFamily hP hg.closed
  have k₂ := hB₂.isTangleGermFamily hP hg.closed
  have k₃ := hB₃.isTangleGermFamily hP hg.closed
  have k₄ := hB₄.isTangleGermFamily hP hg.closed
  obtain ⟨C₁₂, A₁₂, k₁₂, hC₁₂0, hA₁₂0, hC₁₂1, hA₁₂1, -⟩ := k₁.trans k₂ rfl (by simp [h₂0])
  obtain ⟨C₁₃, A₁₃, k₁₃, hC₁₃0, hA₁₃0, hC₁₃1, hA₁₃1, -⟩ :=
    k₁₂.trans k₃ hC₁₂1 (by simp [hA₁₂1, h₃0])
  obtain ⟨C, A, k, hC0, hA0, hC1, hA1, -⟩ := k₁₃.trans k₄ hC₁₃1 (by simp [hA₁₃1, h₄0])
  have hC0' : C 0 = c := by rw [hC0, hC₁₃0, hC₁₂0]
  have hA0' : A 0 = fun j => baryUnco par ∘ β j := by
    rw [hA0, hA₁₃0, hA₁₂0]
    simp [h₁0]
  have hC1' : C 1 = c := by rw [hC1]
  have hA1' : A 1 = fun j => baryUnco par ∘ B₄ 1 j := by
    rw [hA1]
    simp
  -- a width at which the thin bands of the whole family are tangles
  obtain ⟨ε, hε, hthin⟩ := k.exists_pos_forall_isTangleParam_thinBand
  set w : ℝ := min ε (1 / 2) with hw
  have hw0 : 0 < w := lt_min hε (by norm_num)
  have hwε : w ≤ ε := min_le_left _ _
  have hw2 : w ≤ 1 / 2 := min_le_right _ _
  obtain ⟨h', hT⟩ := h.exists_isotopicB_thinBand_clampArc σ (Prod.ext hB he) hw0 hw2
  have hT1 := hthin 1 ⟨zero_le_one, le_rfl⟩ w hw0 hwε
  rw [hC1', hA1'] at hT1
  refine ⟨n, m, c, B₄ 1, w, hT1, σ, hw0, hcol, hT.trans ?_⟩
  have hcongr : ∀ j, ∀ p ∈ bandRect, thinBand w (A 0) j p = thinBand w (clampArc a) j p := by
    intro j p hp
    rw [hA0']
    simp only [thinBand, widthAffine, Function.comp_apply]
    exact (hβa j _ hp.1 _).symm
  refine isotopicB_of_thinBand_family (wd := fun _ => w) k.contMDiff k.contMDiffOn contDiff_const
    (fun u hu => hthin u hu w hw0 hwε) σ ?_ ?_
  · rw [StatedTangle.ofParam_val, hC0']
    exact Prod.ext (by rw [bandSystemSet, bandSystemSet, arcBandSet_congr hcongr])
      (bandEnds_congr hcongr σ).symm
  · rw [StatedTangle.ofParam_val, hC1', hA1']

variable {F : Type v} {E : Type t} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}

/-- **Collar normal form.**  Every stated tangle of a smooth triangulated surface without inner
edges is isotopic to one whose rectangles are, near their ends, vertical bands of constant
height over pairwise different collar lines of the sides. -/
theorem exists_isCollared [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (f : Fin m → F)
      (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (σ : Fin m → Bool → ℤˣ),
      IsCollared lam f a ∧ T.IsotopicB (StatedTangle.ofParam hca σ) := by
  have := lam.t2Space
  rcases isEmpty_or_nonempty F with hF | ⟨⟨f₀⟩⟩
  · exact exists_isCollared_of_isEmpty lam T
  · have hf : Function.Injective (lam.side f₀) := fun k l hkl =>
      (Prod.mk.inj (hside (a₁ := (f₀, k)) (a₂ := (f₀, l)) hkl)).2
    obtain ⟨par, pl, hP, hpar⟩ := h.exists_isTrianglePlane f₀ hf
    obtain ⟨n, m, c, β, w, hca, σ, hw, ⟨k, ξ, cc, h₀, δ, hδ, hc, hne, hβ⟩, hT⟩ :=
      exists_isCollaredGerm_isotopicB hP T
    refine ⟨n, m, _, _, fun _ => f₀, hca, σ, ⟨k, ξ, cc, h₀, δ, w, hδ, hw, hc,
      fun j b j' b' _ hk hξ => hne j b j' b' hk hξ, fun j b τ hτ hτδ s hs => ?_⟩, hT⟩
    obtain ⟨hc0, hcδ, hξ1⟩ := hc j b
    have hmem : (fun τ' => collarPoint (k j b) (ξ j b) (cc j b * |τ' - endParam b|)) τ ∈
        idealTriangle := by
      have h1 : cc j b * |τ - endParam b| ≤ cc j b * δ := mul_le_mul_of_nonneg_left hτδ hc0.le
      exact collarPoint_mem_idealTriangle _ (lt_trans (mul_pos hc0 hδ) hcδ) hξ1
        (mul_nonneg hc0.le (abs_nonneg _)) (h1.trans hcδ.le)
    have e := Surface.IdealTriangulation.arcCurve_of_mem lam f₀
      (x := fun τ' => collarPoint (k j b) (ξ j b) (cc j b * |τ' - endParam b|)) (τ := τ) hmem
    show thinBand w (fun j => baryUnco par ∘ β j) j (τ, s) = (lam.arcCurve f₀ _ τ, _)
    rw [e, ← hpar]
    simp only [thinBand, widthAffine, Function.comp_apply, baryUnco]
    rw [hβ j b τ hτ hτδ]
    simp

end Skein
