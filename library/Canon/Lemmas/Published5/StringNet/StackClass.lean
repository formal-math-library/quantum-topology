import Canon.Lemmas.Published5.StringNet.Class
import Canon.Published5.StringNet.Stack

/-!
# The class of a stack of graphs on the annulus

A null combination of graphs on the annulus stays null when a fixed graph is put on top of all its
members or below them, since the squeezed disc misses the other graph.

## Main results

* `Published5.StringNet.sum_stackGraph_left`, `sum_stackGraph_right`: stacks of null combinations.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C]

variable {V W X : CircleValue C} {n : ℕ} {x : Fin n → k} {M : List (Leg C)} {h : ℂ → Cylinder}
  {y : Fin n → (𝟙_ C ⟶ legsObj M)}

/-- **A null combination with a fixed graph on top of it.** -/
theorem sum_stackGraph_right (G₁ : AnnulusGraph V W) {G : Fin n → AnnulusGraph W X}
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (stackGraph G₁ (G i)) = 0 := by
  have hd' := isSurfaceAut_squeezeDown.disc hd
  have hI : heightMap squeezeDown '' {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} ⊆
      {x | x.2 ∈ Ioo (0 : ℝ) (1 / 4)} := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨lt_min h1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hdis : Disjoint ((heightMap squeezeDown ∘ h) '' unitSquare) (upperGraph G₁).support :=
    disjoint_left.2 fun z hz hz' => absurd (height_of_mem_upperGraph G₁ hz').1
      (not_le.2 ((hI (hd'.mapsTo.image_subset hz)).2.trans (by norm_num)))
  refine SpaceWithLegs.sum_smul_mk k (hd'.mono fun z hz =>
    ⟨(hI hz).1, (hI hz).2.trans (by norm_num)⟩)
    (fun i => (meetAtLegs G₁ (G i)).hasValue_right isPiece_unitSquare hdis
      (HasValue.mapData (heightMap squeezeDown).injective (hy i))) (fun i j => ?_) h0
  have := (meetAtLegs G₁ (G i)).join_congr (meetAtLegs G₁ (G j)) isClosed_empty
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd')).isClosed
    (agreeOutside_self _ _) (by rw [image_comp]; exact AgreeOutside.mapData (ha i j))
    (empty_disjoint _) (by rwa [union_self])
  rwa [empty_union] at this

/-- **A null combination with a fixed graph below it.** -/
theorem sum_stackGraph_left {G : Fin n → AnnulusGraph V W} (G₂ : AnnulusGraph W X)
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (stackGraph (G i) G₂) = 0 := by
  have hd' := isSurfaceAut_squeezeUp.disc hd
  have hI : heightMap squeezeUp '' {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} ⊆
      {x | x.2 ∈ Ioo (3 / 4 : ℝ) 1} := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨(show (3 / 4 : ℝ) < (z.2 + 3) / 4 by linarith).trans_le (le_max_right _ _),
      max_lt h2 (by linarith)⟩
  have hdis : Disjoint ((heightMap squeezeUp ∘ h) '' unitSquare) (lowerGraph G₂).support :=
    disjoint_left.2 fun z hz hz' => absurd (height_of_mem_lowerGraph G₂ hz').1
      (not_le.2 ((hI (hd'.mapsTo.image_subset hz)).1.trans' (by norm_num)))
  refine SpaceWithLegs.sum_smul_mk k (hd'.mono fun z hz =>
    ⟨(hI hz).1.trans' (by norm_num), (hI hz).2⟩)
    (fun i => (meetAtLegs (G i) G₂).hasValue_left isPiece_unitSquare hdis
      (HasValue.mapData (heightMap squeezeUp).injective (hy i))) (fun i j => ?_) h0
  have := (meetAtLegs (G i) G₂).join_congr (meetAtLegs (G j) G₂)
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd')).isClosed isClosed_empty
    (by rw [image_comp]; exact AgreeOutside.mapData (ha i j)) (agreeOutside_self _ _)
    (by rwa [union_self]) (empty_disjoint _)
  rwa [union_empty] at this

end Published5.StringNet
