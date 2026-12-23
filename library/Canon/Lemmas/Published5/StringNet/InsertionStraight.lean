import Canon.Lemmas.Published5.StringNet.InsertionUnit

/-!
# Identity graphs next to vertical strands

When a graph on a surface consists of vertical strands on the collars, from above the height `1`
down to the loose ends, then identity graphs that are inserted into the collars do not change it.

## Main results

* `Published5.StringNet.Collars.insertion_identity_agreeOutside`: the graphs agree everywhere.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet.Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V : A → CircleValue C}

/-- **Identity graphs next to vertical strands** change nothing. -/
theorem insertion_identity_agreeOutside (Γ : GraphWithLegs σ c.interior (c.value V)) {K : Set S}
    (hK : IsCompact K) (hK1 : ∀ a y, c.map a y ∈ K → 1 < y.2)
    (h : Γ.AgreeOutside (strands (c.fallingStrands V
      (straightFall (show (-1 : ℝ) < 2 by norm_num)))) K) :
    (collarInsertion Γ fun a => identityGraph (V a)).AgreeOutside Γ.toGraphData ∅ := by
  have := σ.t2Space
  have hP := c.isSurfaceEmbedding_shift isCollarChange_prolong
  have h1 : prolong (-1) = -1 := by
    rw [prolong_apply]
    norm_num
  have h2 : prolong 2 = 2 := isCollarChange_prolong.apply_of_le 2 one_le_two
  -- the points which the change of the height fixes
  have hfix : ∀ x, (∀ a y, c.map a y = x → 1 ≤ y.2) → c.shift prolong x = x := fun x hx => by
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx'
    · rw [c.shift_map]
      exact congrArg (c.map a) (Prod.ext rfl (isCollarChange_prolong.apply_of_le _ (hx a y rfl)))
    · exact c.shift_of_forall _ hx'
  have himage : c.shift prolong '' K = K := by
    refine (image_congr fun x hx => hfix x fun a y e => (hK1 a y (e ▸ hx)).le).trans ?_
    exact image_id' K
  have hstrands : (strands (c.fallingStrands V ((straightFall (show (-1 : ℝ) < 2 by
      norm_num)).trans prolong.dual))).AgreeOutside (strands (c.fallingStrands V
        (straightFall (show (-1 : ℝ) < 2 by norm_num)))) K := by
    constructor <;> refine c.fallingStrands_occursOutside (.inl ?_) (.inl ?_) <;>
      simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
        OrderDual.ofDual_toDual, h1, h2]
  have e₁ : (mapData (c.shift prolong) Γ.toGraphData).AgreeOutside Γ.toGraphData K := by
    have h' := agreeOutside_image (φ := c.shift prolong) h
    rw [himage, c.mapData_fallingStrands] at h'
    exact AgreeOutside.trans h' (AgreeOutside.trans hstrands ⟨h.2, h.1⟩)
  have hbelow : ∀ {a y m}, c.map a y ∉ (⋃ a, c.map a '' {x | x.2 ≤ m}) → m ≤ y.2 := fun hy =>
    le_of_not_ge fun hm => hy (mem_iUnion.2 ⟨_, _, hm, rfl⟩)
  have e₂ : (mapData (c.shift prolong) Γ.toGraphData).AgreeOutside Γ.toGraphData
      (⋃ a, c.map a '' {x | x.2 ≤ 1}) :=
    agreeOutside_mapData (ψ := id) Γ.toColouredGraph hP.continuous continuous_id
      (c.isClosed_below zero_le_one) (fun x hx => hfix x ?_) fun x hx => hfix x ?_
  · have e := agreeOutside_inter (imageGraph hP (mapsTo_univ _ _) Γ.toColouredGraph)
      Γ.toColouredGraph hK.isClosed (c.isClosed_below zero_le_one) e₁ e₂
    have h3 := c.agreeOutside_insertion_identity Γ
    refine AgreeOutside.trans ⟨h3.2, h3.1⟩ (agreeOutside_mono ?_ e)
    rintro x ⟨hx, hx'⟩
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hx'
    exact (hK1 a y hx).not_ge hy
  · rintro a y rfl
    rw [c.shift_map] at hx
    exact prolong.le_iff_le.1 ((isCollarChange_prolong.apply_of_le 1 le_rfl).trans_le (hbelow hx))
  · rintro a y rfl
    exact hbelow hx

end Published5.StringNet.Collars
