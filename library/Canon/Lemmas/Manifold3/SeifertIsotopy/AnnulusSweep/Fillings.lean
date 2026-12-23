/-
Fillings of Jordan curves read as homotopies of loops.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Topology.DiscCone

/-!
# Fillings and homotopies

A map fills a Jordan curve in a set exactly when a loop round the curve is null homotopic in the
set. A map of the region between the unit circle and a curve about it gives a homotopy between
the loops round the two.

## Main results

* `Manifold3.SeifertIsotopy.hasFilling_iff_nullhomotopic`
* `Manifold3.SeifertIsotopy.exists_homotopic_of_annulus`
-/

open Set Metric Function

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {a : ℂ → M} {T : Set M}

/-- A map fills a curve in a set exactly when the loop round it is null homotopic there. -/
theorem hasFilling_iff_nullhomotopic {γ : C(Circle, ℂ)} (hγ : Injective γ) (ρ : C(Circle, T))
    (hρ : ∀ ζ, (ρ ζ : M) = a (γ ζ)) :
    Jordan.HasFilling a (range γ) T ↔ ρ.Nullhomotopic := by
  classical
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell_sphere one_pos]
  rw [Circle.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨F, hF, hFT, hFa⟩
    obtain ⟨H, hHc, -, hHim, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
      (γ' := γ) continuous_subtype_val Circle.coe_injective γ.continuous hγ
    rw [hcell] at hHc hHim
    have hmem : MapsTo H (closedBall 0 1) (Jordan.cell (range γ)) := fun z hz =>
      hHim ▸ mem_image_of_mem H hz
    refine ⟨⟨fun z => ⟨F (H z), hFT (hmem z.2)⟩,
      ((continuousOn_iff_continuous_domRestrict.1 (hF.comp hHc hmem))).subtype_mk _⟩, fun ζ => ?_⟩
    refine Subtype.ext ?_
    show F (H (Circle.toClosedBall ζ : ℂ)) = _
    rw [hρ, ← hFa (mem_range_self ζ)]
    exact congrArg F (hHγ ζ)
  · rintro ⟨g, hg⟩
    obtain ⟨G, hGc, -, hGim, hGγ⟩ := Jordan.schoenflies (γ := γ)
      (γ' := fun ζ : Circle => (ζ : ℂ)) γ.continuous hγ continuous_subtype_val Circle.coe_injective
    rw [hcell] at hGim
    have hmem : MapsTo G (Jordan.cell (range γ)) (closedBall 0 1) := fun z hz =>
      hGim ▸ mem_image_of_mem G hz
    refine ⟨fun z => if h : z ∈ Jordan.cell (range γ) then g ⟨G z, hmem h⟩ else a z, ?_,
      fun z hz => by simp only [dif_pos hz]; exact Subtype.coe_prop _, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (g.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk fun z => hmem z.2))).congr
        fun z => ?_
      simp [z.2]
    · rintro _ ⟨ζ, rfl⟩
      simp only [dif_pos (Jordan.subset_cell _ (mem_range_self ζ))]
      rw [← hρ, ← hg]
      exact congrArg (fun x => (g x : M)) (Subtype.ext (hGγ ζ))

/-- **The homotopy across an annulus.** -/
theorem exists_homotopic_of_annulus {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hin : closedBall (0 : ℂ) 1 ⊆ Jordan.inside J) {F : ℂ → M}
    (hF : ContinuousOn F (Jordan.cell J \ ball 0 1))
    (hFT : MapsTo F (Jordan.cell J \ ball 0 1) T) (hFa : EqOn F a (sphere 0 1 ∪ J)) :
    ∃ (δ : C(Circle, ℂ)) (ρ₀ ρ₁ : C(Circle, T)), Injective δ ∧ range δ = J ∧
      (∀ ζ, (ρ₀ ζ : M) = a ζ) ∧ (∀ ζ, (ρ₁ ζ : M) = a (δ ζ)) ∧ ρ₀.Homotopic ρ₁ := by
  have hcpt := hJ.isCompact_cell
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨G, hGc, hGi, hGim, hG0, hG1⟩ :=
    Jordan.exists_annulus_map_inner hγ hinj one_pos hin
  set X := Jordan.cell (range γ) \ ball (0 : ℂ) 1
  have hX : IsCompact X := hcpt.diff isOpen_ball
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  let G' : X → Circle × unitInterval := fun z =>
    ⟨(G z).1, ⟨(G z).2, (hGim ▸ mem_image_of_mem G z.2 : G z ∈ univ ×ˢ Icc 0 1).2⟩⟩
  have hG'c : Continuous G' := by
    have := continuousOn_iff_continuous_domRestrict.1 hGc
    exact (continuous_fst.comp this).prodMk ((continuous_snd.comp this).subtype_mk _)
  have hG'b : Bijective G' := by
    refine ⟨fun x y h => Subtype.ext (hGi x.2 y.2 ?_), fun p => ?_⟩
    · exact Prod.ext (congrArg Prod.fst h :) (congrArg (fun q => (q.2 : ℝ)) h :)
    · obtain ⟨z, hz, hzp⟩ : ((p.1, (p.2 : ℝ)) : Circle × ℝ) ∈ G '' X :=
        hGim.symm ▸ ⟨mem_univ _, p.2.2⟩
      exact ⟨⟨z, hz⟩, Prod.ext (congrArg Prod.fst hzp :) (Subtype.ext (congrArg Prod.snd hzp :))⟩
  let e : X ≃ₜ Circle × unitInterval :=
    hG'c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G' hG'b)
  let K : C(unitInterval × Circle, T) := ⟨fun p => ⟨F (e.symm (p.2, p.1)), hFT (e.symm _).2⟩,
    ((continuousOn_iff_continuous_domRestrict.1 hF).comp
      (e.symm.continuous.comp (continuous_snd.prodMk continuous_fst))).subtype_mk _⟩
  have h0 : ∀ ζ : Circle, (e.symm (ζ, 0) : ℂ) = ζ := fun ζ => by
    have hm : (ζ : ℂ) ∈ X := ⟨Jordan.inside_subset_cell _ (hin (by simp [Circle.norm_coe])), by simp [Circle.norm_coe]⟩
    have he : e.symm (ζ, 0) = ⟨ζ, hm⟩ := by
      rw [Homeomorph.symm_apply_eq]
      show (ζ, (0 : unitInterval)) = G' ⟨ζ, hm⟩
      have hg := hG0 ζ
      rw [Complex.ofReal_one, one_mul] at hg
      exact Prod.ext (by simp [G', hg]) (Subtype.ext (by simp [G', hg]))
    rw [he]
  have h1 : ∀ ζ : Circle, (e.symm (ζ, 1) : ℂ) ∈ range γ := fun ζ => by
    obtain ⟨w, hw, hwp⟩ : ((ζ, (1 : ℝ)) : Circle × ℝ) ∈ G '' range γ := hG1.symm ▸ ⟨mem_univ _, rfl⟩
    have hwX : w ∈ X := ⟨Jordan.subset_cell _ hw, fun h => (Jordan.disjoint_inside _).le_bot
      ⟨hin (ball_subset_closedBall h), hw⟩⟩
    have he : e.symm (ζ, 1) = ⟨w, hwX⟩ := by
      rw [Homeomorph.symm_apply_eq]
      show (ζ, (1 : unitInterval)) = G' ⟨w, hwX⟩
      exact Prod.ext (by simp [G', hwp]) (Subtype.ext (by simp [G', hwp]))
    rw [he]
    exact hw
  let δ : C(Circle, ℂ) := ⟨fun ζ => (e.symm (ζ, 1) : ℂ),
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  refine ⟨δ, ⟨fun ζ => K (0, ζ), by fun_prop⟩, ⟨fun ζ => K (1, ζ), by fun_prop⟩,
    fun x y h => congrArg Prod.fst (e.symm.injective (Subtype.ext h)),
    Subset.antisymm (range_subset_iff.2 h1) fun w hw => ?_, fun ζ => ?_, fun ζ => ?_,
    ⟨⟨K, fun ζ => rfl, fun ζ => rfl⟩⟩⟩
  · have hwX : w ∈ X := ⟨Jordan.subset_cell _ hw, fun h => (Jordan.disjoint_inside _).le_bot
      ⟨hin (ball_subset_closedBall h), hw⟩⟩
    have hw1 : (G w).2 = 1 := (hG1 ▸ mem_image_of_mem G hw : G w ∈ univ ×ˢ {(1 : ℝ)}).2
    refine ⟨(G w).1, ?_⟩
    show (e.symm ((G w).1, 1) : ℂ) = w
    have he : e.symm ((G w).1, 1) = ⟨w, hwX⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Prod.ext rfl (Subtype.ext hw1.symm)
    rw [he]
  · show F (e.symm (ζ, 0)) = a ζ
    rw [h0]
    exact hFa (Or.inl (by simp [Circle.norm_coe]))
  · show F (e.symm (ζ, 1)) = a (δ ζ)
    exact hFa (Or.inr (h1 ζ))

end Manifold3.SeifertIsotopy
