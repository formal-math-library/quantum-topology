import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ProductEndedPaths

/-!
# Elements of product-ended embeddings, and moving their intervals

An embedding of a bordism with product ends and two intervals within the products give an element
of the bordisms in one direction. Moving the intervals within the products gives a path of edges
whose vertices run through thickenings of the boundary embeddings only, and intervals outside the
times of the bordism lie in products of every width.

## Main definitions

* `Canon.Bordism.IsInEnds`: the first interval is in the incoming, the last in the outgoing product.
* `Canon.Bordism.farGrid`: two intervals outside given times.

## Main results

* `Canon.Bordism.exists_edge_of_grids`: intervals move within the products.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N} {a : M.carrier → ℕ → ℝ}
  {b : N.carrier → ℕ → ℝ} {u v η : ℝ} {f : W.carrier → (ℕ → ℝ) × ℝ}

/-- An embedding with product ends and intervals within the products are element data, constant
over any simplex. -/
theorem IsProductEnded.isElementData (h : IsProductEnded W a b u v η f) {l : ℕ}
    {k : Fin 1 → ℕ} {I : IntervalGrid k l}
    (hI : ∀ s j, (I 0).hi j s < u + η ∨ v - η < (I 0).lo j s) :
    IsElementData W I (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ u) (fun _ ↦ v) η fun _ ↦ f :=
  IsElementData.of_intervals (isSimplexFamily_const h.exists_immersed.choose_spec) continuous_const
    continuous_const (fun _ ↦ h) hI

/-- The grid has its first interval in the incoming and its last in the outgoing product. -/
def IsInEnds {l : ℕ} (u v η : ℝ) (I : IntervalGrid (stepIndex ⦋1⦌) l) : Prop :=
  ∀ s, (I 0).hi 0 s < u + η ∧ v - η < (I 0).lo 1 s

/-- Each interval of a grid in the ends lies in the incoming or in the outgoing product. -/
theorem IsInEnds.mem_zone {l : ℕ} {I : IntervalGrid (stepIndex ⦋1⦌) l} (hI : IsInEnds u v η I)
    (s : TopologicalSimplex l) (j : Fin (stepIndex ⦋1⦌ 0 + 1)) :
    (I 0).hi j s < u + η ∨ v - η < (I 0).lo j s :=
  (Fin.forall_fin_two (p := fun j : Fin 2 ↦ (I 0).hi j s < u + η ∨ v - η < (I 0).lo j s)).2
    ⟨Or.inl (hI s).1, Or.inr (hI s).2⟩ j

/-- The coordinate of a point of the segment. -/
def segmentTime : C(TopologicalSimplex (SimplexCategory.mk 1).len, unitInterval) :=
  ⟨fun s ↦ ⟨s.1 1, s.2.1 1, (Finset.single_le_sum (fun i _ ↦ s.2.1 i)
    (Finset.mem_univ 1)).trans_eq s.2.2⟩,
    ((continuous_apply _).comp continuous_subtype_val).subtype_mk _⟩

/-- The two ends of the segment have the coordinates `0` and `1`. -/
theorem segmentTime_map_δ (i : Fin 2) (s : TopologicalSimplex (SimplexCategory.mk 0).len) :
    (segmentTime (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) =
      if i = 1 then 0 else 1 := by
  show (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s).1 1 = _
  rw [TopologicalSimplex.map_δ_apply]
  have h₀ : s.1 0 = 1 := by simpa using s.2.2
  fin_cases i <;> simp [h₀, Fin.insertNth, Fin.succAboveCases]

/-- The grid running linearly from one grid to another. -/
def gridPath (I J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len) :
    IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 1).len :=
  (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌)).combine
    (J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌)) segmentTime

variable {I J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}

/-- The linear path between two grids in the ends stays in the ends. -/
theorem IsInEnds.gridPath (hI : IsInEnds u v η I) (hJ : IsInEnds u v η J) :
    IsInEnds u v η (gridPath I J) := fun s ↦
  ⟨convex_Iio (u + η) (hI _).1 (hJ _).1 (sub_nonneg.2 (segmentTime s).2.2) (segmentTime s).2.1
      (sub_add_cancel 1 _),
    convex_Ioi (v - η) (hI _).2 (hJ _).2 (sub_nonneg.2 (segmentTime s).2.2) (segmentTime s).2.1
      (sub_add_cancel 1 _)⟩

/-- The linear path between two grids starts at the first and ends at the second. -/
theorem gridPath_reindex (I J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len)
    (i : Fin 2) :
    (gridPath I J).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) =
      if i = 1 then I else J := by
  have hs : ∀ s, TopologicalSimplex.map (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌)
      (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) = s := fun s ↦ by
    rw [← ContinuousMap.comp_apply, ← TopologicalSimplex.map_comp,
      show (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
        SimplexCategory.hom_zero_zero _, TopologicalSimplex.map_id, ContinuousMap.id_apply]
  funext m
  refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  all_goals
    simp only [gridPath, IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.reindex,
      IntervalFamily.reindex, Function.comp_apply, segmentTime_map_δ, hs]
    fin_cases i <;> simp

/-- Intervals move within the products: the elements are joined by a path of edges whose vertices
run through thickenings of the boundary embeddings. -/
theorem exists_edge_of_grids (h : IsProductEnded W a b u v η f) (hI : IsInEnds u v η I)
    (hJ : IsInEnds u v η J) :
    ∃ r : SSet.Edge (X := ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌)
        (elementFamily (h.isElementData hI.mem_zone)) (elementFamily (h.isElementData hJ.mem_zone)),
      (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋1⦌)
          r.edge =
        thickeningFamily ((gridPath I J).reindex
          (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (𝟙 ⦋1⦌))
          (h.isElementData (hI.gridPath hJ).mem_zone).isEmbeddingFamily_in ∧
      (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋1⦌)
          r.edge =
        thickeningFamily ((gridPath I J).reindex
          (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (𝟙 ⦋1⦌))
          (h.isElementData (hI.gridPath hJ).mem_zone).isEmbeddingFamily_out := by
  let D := h.isElementData (hI.gridPath hJ).mem_zone
  refine ⟨(elementEdge D).ofEq
    (elementFamily_congr _ (h.isElementData hI.mem_zone) (by simp [gridPath_reindex])
      rfl rfl rfl rfl rfl)
    (elementFamily_congr _ (h.isElementData hJ.mem_zone) (by simp [gridPath_reindex])
      rfl rfl rfl rfl rfl), ?_, ?_⟩
  · exact vertexMap_elementFamily_zero (L := ⦋1⦌) D fun s ↦ (hI.gridPath hJ s).1.le
  · exact vertexMap_elementFamily_one (L := ⦋1⦌) D fun s ↦ (hI.gridPath hJ s).2.le

/-- Two intervals outside the times from `u` to `v`. -/
def farGrid {l : ℕ} (u v : ℝ) (h : u ≤ v) : IntervalGrid (stepIndex ⦋1⦌) l := fun _ ↦
  { lo := fun j _ ↦ if j = 0 then u - 2 else v + 1
    hi := fun j _ ↦ if j = 0 then u - 1 else v + 2
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun j _ ↦ by split_ifs <;> linarith
    monotone_lo := fun _ j j' hjj ↦ by
      dsimp only
      split_ifs with h₁ h₂ h₂ <;>
        first | linarith | exact absurd (le_antisymm (h₂ ▸ hjj) (Fin.zero_le j)) h₁
    monotone_hi := fun _ j j' hjj ↦ by
      dsimp only
      split_ifs with h₁ h₂ h₂ <;>
        first | linarith | exact absurd (le_antisymm (h₂ ▸ hjj) (Fin.zero_le j)) h₁ }

/-- Far intervals lie in products of every width at any times between. -/
theorem isInEnds_farGrid {l : ℕ} {U V : ℝ} (h : U ≤ V) (hu : U ≤ u) (hv : v ≤ V) (hη : 0 < η) :
    IsInEnds (l := l) u v η (farGrid U V h) := fun s ↦ by
  constructor
  · show (if (0 : Fin 2) = 0 then U - 1 else V + 2) < u + η
    simp only [if_true]; linarith
  · show v - η < (if (1 : Fin 2) = 0 then U - 2 else V + 1)
    simp only [show ¬ (1 : Fin 2) = 0 by decide, if_false]; linarith

end Canon.Bordism
