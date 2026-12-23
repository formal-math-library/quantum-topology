/-
The standard discs and frame of the middle level of the height on Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Essential

/-!
# The standard frame

The two standard discs of the middle level are essential and miss the cores, the bottom one does
not separate the bottom side and the top one parts the upper cores, and the chart of the level
with the banks and windings is a frame along them.

## Main results

* `Manifold3.SeifertBlocks.exists_levelFrame`
* `Manifold3.SeifertBlocks.exists_standard_discs`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))

include hε hε' in
/-- **The middle level has a frame along the standard discs**, with the standard chart. -/
theorem exists_levelFrame :
    ∃ F : LevelFrame (B.height ε ⁻¹' {midValue}) (B.height ε ⁻¹' Iic midValue)
      (B.height ε ⁻¹' Ici midValue) (B.bottomDisc hg) (B.topDisc hg) α β,
      F.chart = B.levelChart hg :=
  ⟨{ chart := B.levelChart hg
     part := B.topPart ε
     bank := B.levelBank hg
     level_subset := fun _ hx => ⟨le_of_eq hx, ge_of_eq hx⟩
     image_chart := B.image_levelChart hε hε' hg
     map_nhds := fun _ hz => B.map_levelChart_nhds hε hε' hg hz
     chart_eq_iff := fun _ hz _ hw => B.levelChart_eq_iff hε hε' hg hz hw
     chart_mem_dividing := fun _ hz => B.levelChart_mem_topDisc_iff hε hε' hg hz
     injective_bank := fun _ hp => B.injective_levelBank hg hp
     range_bank := fun _ hp => B.range_levelBank hε hε' hg hp
     bank_add := fun _ hp m n => B.levelBank_add hg hp m n
     bank_mem_dividing := fun _ hp u => B.levelBank_mem_topDisc_iff hε hε' hg hp u
     bank_half := fun _ hp _ _ hr hi => B.levelBank_half hg hp hr hi
     tendsto_bank := fun _ hp u => B.tendsto_levelChart hg hp u
     union_part := B.topPart_union
     inter_part := B.topPart_inter hε hε' hg
     isClosed_part := fun i _ => B.isClosed_topPart i
     image_strip := B.image_spotStrip_subset hε hε' hg
     bottom_winding := B.exists_bottom_winding hε hε' hg
     part_winding := fun _ hi => B.exists_part_winding hε hε' hg hi }, rfl⟩

include hε hε' in
/-- **The standard discs**: essential, off the cores, the bottom one not separating and the top
one parting the upper cores. -/
theorem exists_standard_discs :
    (IsEssentialDiscRel (B.height ε ⁻¹' {midValue}) (B.bottomDisc hg) ∧
        B.bottomDisc hg ⊆ B.height ε ⁻¹' Iic midValue ∧
        Disjoint (B.bottomDisc hg) (range fun t => B.torus 0 (t, 0)) ∧
        IsPreconnected ((B.height ε ⁻¹' Iic midValue) \ B.bottomDisc hg)) ∧
      (IsEssentialDiscRel (B.height ε ⁻¹' {midValue}) (B.topDisc hg) ∧
        B.topDisc hg ⊆ B.height ε ⁻¹' Ici midValue ∧
        Disjoint (B.topDisc hg)
          ((range fun t => B.torus 1 (t, 0)) ∪ range fun t => B.torus 2 (t, 0)) ∧
        ∀ C ⊆ (B.height ε ⁻¹' Ici midValue) \ B.topDisc hg, IsPreconnected C →
          Disjoint C (range fun t => B.torus 1 (t, 0)) ∨
            Disjoint C (range fun t => B.torus 2 (t, 0))) := by
  refine ⟨⟨B.isEssentialDiscRel_bottomDisc hε hε' hg, ?_, ?_,
    B.isPreconnected_bottom_sdiff hε hε' hg⟩, B.isEssentialDiscRel_topDisc hε hε' hg, ?_, ?_,
    fun C hC hc => B.disjoint_or_disjoint_of_isPreconnected hε hε' hg hC hc⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ((B.mem_bottomDisc_iff hε hε' hg
      (inPants_real (hq.2.trans_lt (bottomWidth_lt_one hg _)))).1 ⟨q, hq, rfl⟩).2.2
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨t, ht⟩
    exact B.middlePoint_ne_core (inPants_real (hq.2.trans_lt (bottomWidth_lt_one hg _))) 0 t
      ht.symm
  · rintro _ ⟨q, hq, rfl⟩
    exact ((B.mem_topDisc_iff hε hε' hg (inPants_of_le_topWidth hε hε' hg hq.2)).1
      ⟨q, hq, rfl⟩).2
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ (⟨t, ht⟩ | ⟨t, ht⟩) <;>
      exact B.middlePoint_ne_core (inPants_of_le_topWidth hε hε' hg hq.2) _ t ht.symm

end Manifold3.SeifertBlocks
