/-
Isomorphisms of fibres carried by a continuous map of families keep open sets.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family

/-!
# Open sets met by the fibres of a continuous map

For a map of total spaces which is continuous over a compact neighbourhood, if at the centre only
points of an open set go to the value of a section, then over nearby points only points of that
set do.  For a map from the total space of model curves this says that the inverse isomorphisms of
the fibres send the values of a section near an open set of points of the core into that set.

## Main results

* `StableMappingClass.Moduli.eventually_mem_of_map_eq`.
* `StableMappingClass.Moduli.CoverDiscs.eventually_mem_ofCore_image`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

/-- Points over the parameters near `b₀` that go to the value of a section lie in an open set
containing those over `b₀`. -/
theorem eventually_mem_of_map_eq {E E' P : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace E'] [TopologicalSpace P] [T2Space P] {π : E' → P} (hπ : Continuous π)
    {L : E' → E} {B : Set P} {b₀ : P} (hB : B ∈ 𝓝 b₀) (hK : IsCompact (π ⁻¹' B))
    (hL : ContinuousOn L (π ⁻¹' B)) {s : P → E} (hs : ContinuousAt s b₀) {O : Set E'}
    (hO : IsOpen O) (h₀ : ∀ z, π z = b₀ → L z = s b₀ → z ∈ O) :
    ∀ᶠ b in 𝓝 b₀, ∀ z, π z = b → L z = s b → z ∈ O := by
  have hclosed : IsClosed ((fun z => (π z, L z)) '' (π ⁻¹' B \ O)) :=
    ((hK.diff hO).image_of_continuousOn
      ((hπ.continuousOn.prodMk hL).mono sdiff_subset)).isClosed
  have hb₀ : (b₀, s b₀) ∉ (fun z => (π z, L z)) '' (π ⁻¹' B \ O) := fun ⟨z, hz, he⟩ =>
    hz.2 (h₀ z (congrArg Prod.fst he) (congrArg Prod.snd he))
  filter_upwards [hB, (continuousAt_id.prodMk hs).eventually
    (hclosed.isOpen_compl.mem_nhds hb₀)] with b hbB hb z hz hzs
  by_contra hzO
  exact hb ⟨z, ⟨mem_preimage.2 (hz.symm ▸ hbB), hzO⟩, by simp [hz, hzs]⟩

namespace CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {w : (Fin d → ℂ) → Param F.crit C.nodes n} (hw : F.IsSmoothingFamily w)

/-- **Inverse isomorphisms of fibres keep open sets of the core.**  If a continuous map out of the
total space sends only points of `V` to the value of a section at the centre, then at nearby
parameters the points sent to the value of the section come from `V`. -/
theorem eventually_mem_ofCore_image {E : Type*} [TopologicalSpace E] [T2Space E]
    {L : F.TotalSpace hw → E} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hL : ContinuousOn L (F.totalProj hw ⁻¹' closedBall 0 ρ))
    {s : (Fin d → ℂ) → E} (hs : ContinuousAt s 0) {V : Set C.carrier} (hV : IsOpen V)
    (h₀ : ∀ y, L (F.totalIncl hw ⟨0, mem_ball_self one_pos⟩ y) = s 0 →
      ∃ v : F.core, (v : C.carrier) ∈ V ∧ y = F.ofCore _ _ v) :
    ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ hb : b ∈ ball (0 : Fin d → ℂ) 1,
      ∀ y, L (F.totalIncl hw ⟨b, hb⟩ y) = s b →
        ∃ v : F.core, (v : C.carrier) ∈ V ∧ y = F.ofCore _ _ v := by
  set O : Set (F.TotalSpace hw) :=
    F.toTotal hw '' ((F.family hw).inl '' {p | (p.2 : C.carrier) ∈ V}) with hO
  have hOo : IsOpen O := by
    rw [hO, Equiv.image_eq_preimage_symm]
    exact ((F.family hw).isOpenEmbedding_inl.isOpenMap _
      (hV.preimage (continuous_subtype_val.comp continuous_snd))).preimage
        (F.contMDiff_toTotal hw).2.continuous
  have hcl : closedBall (0 : Fin d → ℂ) ρ ⊆ unitBall d := closedBall_subset_ball hρ1
  have hev := eventually_mem_of_map_eq (π := F.totalProj hw)
    (F.contMDiff_totalProj hw).continuous (closedBall_mem_nhds _ hρ)
    (F.isCompact_totalProj_preimage hw (isCompact_closedBall _ _) hcl) hL hs hOo
    fun z hz hzs => by
      obtain ⟨y, rfl⟩ : z ∈ range (F.totalIncl hw ⟨0, mem_ball_self one_pos⟩) := by
        rw [F.range_totalIncl]; exact hz
      obtain ⟨v, hv, rfl⟩ := h₀ y hzs
      exact ⟨(F.family hw).inl (⟨0, mem_ball_self one_pos⟩, v), ⟨_, hv, rfl⟩,
        congrArg (F.toTotal hw) (F.fibreIncl_ofCore hw _ v).symm⟩
  refine hev.mono fun b hb' hb y hy => ?_
  have hproj : F.totalProj hw (F.totalIncl hw ⟨b, hb⟩ y) = b :=
    (F.range_totalIncl hw ⟨b, hb⟩).subset (mem_range_self y)
  obtain ⟨q, ⟨⟨b', v⟩, hv, rfl⟩, he⟩ := hb' _ hproj hy
  have hb'' : (b' : Fin d → ℂ) = b := by
    rw [← hproj, ← he]
    simp only [totalProj, Equiv.symm_apply_apply]
    rfl
  obtain rfl : b' = ⟨b, hb⟩ := Subtype.ext hb''
  refine ⟨v, hv, F.injective_totalIncl hw ⟨b, hb⟩ ?_⟩
  rw [← he]
  simp only [totalIncl, fibreIncl_ofCore]

end CoverDiscs

end StableMappingClass.Moduli
