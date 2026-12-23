/-
Graphs on the annulus below graphs whose legs all run out of it.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Join
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OutLegs

/-!
# Stacks below a graph with outward legs

A graph on the annulus is put below a graph whose legs all run out of the annulus. The legs between
them are joined, and the upper legs stay.

## Main definitions

* `Links5.StringNet.outStack`: the stack.

## Main results

* `Links5.StringNet.outStack_near_upper`, `Links5.StringNet.outStack_near_lower`: its two halves.
* `Links5.StringNet.sum_outStack_left`, `Links5.StringNet.sum_outStack_right`: stacks of null
  combinations.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet hiding strands
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C}

/-- A graph with outward legs squeezed, with the loose ends below, into the upper half. -/
def upperOut (G : OutGraph V W) : ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (mapData (heightMap squeezeUp) G.toGraphData)
    ⟨mapGraph isSurfaceAut_squeezeUp (mapsTo_univ _ _) G.toColouredGraph, rfl⟩

/-- The upper graph lies above the middle height and meets it in the loose ends below. -/
theorem height_of_mem_upperOut (G : OutGraph V W) {x : Cylinder} (hx : x ∈ (upperOut G).support) :
    1 / 2 ≤ x.2 ∧ (x.2 = 1 / 2 → ∃ p ∈ W.points, x = proj ⟨p.1, 1 / 2⟩) := by
  rw [upperOut, support_mapData] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨⟨h0, -⟩, h1, -⟩ := height_of_mem_out G hx
  have e : squeezeUp (-1) = 1 / 2 := by
    rw [squeezeUp_apply]
    norm_num
  change 1 / 2 ≤ squeezeUp x.2 ∧ (squeezeUp x.2 = 1 / 2 → _)
  rw [← e, squeezeUp.le_iff_le, squeezeUp.injective.eq_iff]
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h1 h
  exact ⟨p, hp, Prod.ext rfl rfl⟩

/-- The squeezed graphs meet in ends of legs. -/
theorem meetAtLegs_out (G : OutGraph V W) (N : AnnulusGraph W X) :
    MeetAtLegs (upperOut G) (lowerGraph N) := by
  intro x h₁ h₂
  obtain ⟨hx, h₁'⟩ := height_of_mem_upperOut G h₁
  obtain ⟨p, hp, rfl⟩ := h₁' (le_antisymm (height_of_mem_lowerGraph N h₂).1 hx)
  obtain ⟨e₁, c₁, a₁, b₁⟩ := exists_bottom_out G hp
  obtain ⟨e₂, c₂, a₂, b₂⟩ := exists_top N hp
  refine ⟨e₁, e₂, (congrArg (heightMap squeezeUp) b₁).trans (Prod.ext rfl ?_),
    (congrArg (heightMap squeezeDown) b₂).trans (Prod.ext rfl ?_), a₁, a₂, c₁.trans c₂.symm⟩
  · change max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2
    norm_num
  · change min (2 : ℝ) (2 / 4) = 1 / 2
    norm_num

/-- Near the upper circle the upper graph consists of the legs. -/
theorem upperOut_agreeOutside (G : OutGraph V W) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    (upperOut G).AgreeOutside (Published5.StringNet.strands (outLegs V X)) {x | x.2 ≤ 1 - ε} := by
  obtain ⟨ε, h0, h1, ha⟩ := exists_agreeOutside_out G
  refine ⟨ε / 4, by linarith, by linarith, AgreeOutside.trans (agreeOutside_mono ?_
    (AgreeOutside.mapData (φ := heightMap squeezeUp) ha)) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx := hx.2
    change max x.2 ((x.2 + 3) / 4) ≤ 1 - ε / 4
    exact max_le (by linarith) (by linarith)
  · have h2 : squeezeUp 2 = 2 := by rw [squeezeUp_apply]; norm_num
    have h3 : squeezeUp (3 / 4) = 15 / 16 := by rw [squeezeUp_apply]; norm_num
    have h4 : squeezeUp (1 / 4) = 13 / 16 := by rw [squeezeUp_apply]; norm_num
    have h5 : squeezeUp (-1) = 1 / 2 := by rw [squeezeUp_apply]; norm_num
    rw [outLegs_eq, outLegs_eq]
    refine AgreeOutside.trans (mapData_pillars squeezeUp (by norm_num) (by norm_num) _) ?_
    rw [h2, h3, h4, h5]
    exact pillars_above (by norm_num) (.inr ⟨rfl, by linarith, by linarith⟩) (by linarith)
      (by linarith) (by linarith) (by linarith)

/-- **The legs of the joined graph.** -/
theorem out_agree (G : OutGraph V W) (N : AnnulusGraph W X) :
    ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
      (meetAtLegs_out G N).join.AgreeOutside (Published5.StringNet.strands (outLegs V X)) K := by
  obtain ⟨ε₁, h1, h1', a₁⟩ := upperOut_agreeOutside (X := X) G
  obtain ⟨ε₂, h2, h2', a₂⟩ := lowerGraph_agreeOutside (V := V) N
  refine ⟨{x | x.2 ≤ 1 - ε₁} ∩ {x | ε₂ ≤ x.2}, fun x hx => ⟨h2.trans_le hx.2,
    lt_of_le_of_lt hx.1 (by linarith)⟩, ?_, join_agreeOutside_strands _ (fun p hp => ?_)
      (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
        (disjoint_left.2 fun x hx hx' => ?_) (fun x hx => ?_) (fun x hx => ?_) a₁
          (AgreeOutside.trans a₂ ?_)⟩
  · exact (isCompact_annulus ε₂ (1 - ε₁)).of_isClosed_subset
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const continuous_snd)) fun x hx => ⟨hx.2, hx.1⟩
  · rcases List.mem_append.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 h <;>
      exact continuous_proj.comp AffineMap.lineMap_continuous
  · have hx : 1 - ε₁ < x.2 := not_le.1 hx
    have hx' : x.2 < ε₂ := not_le.1 hx'
    linarith
  · exact (height_of_mem_lowerGraph N hx).1.trans (by linarith)
  · exact (height_of_mem_upperOut G hx).1.trans' (by linarith)
  · rw [outLegs_eq]
    exact pillars_below (by norm_num) (.inr ⟨rfl, by linarith, by linarith⟩) (by linarith)
      (by linarith) (by linarith) (by linarith)

/-- A graph with outward legs with a graph on the annulus below it. -/
def outStack (G : OutGraph V W) (N : AnnulusGraph W X) : OutGraph V X where
  toColouredGraph := (meetAtLegs_out G N).join
  agree := out_agree G N

section Near

variable (G : OutGraph V W) (N : AnnulusGraph W X) {x : Cylinder}

/-- **The lower half of a stack** is the graph on the annulus. -/
theorem outStack_near_lower (hx : x.2 < 1 / 2) :
    AgreeNear x (outStack G N).toGraphData (lowerGraph N).toGraphData :=
  .of_agreeOutside (isClosed_support (upperOut G)) (meetAtLegs_out G N).join_agreeOutside_right
    fun h => (height_of_mem_upperOut G h).1.not_gt hx

/-- **The upper half of a stack** is the graph with outward legs. -/
theorem outStack_near_upper (hx : 1 / 2 < x.2) :
    AgreeNear x (outStack G N).toGraphData (upperOut G).toGraphData :=
  .of_agreeOutside (isClosed_support (lowerGraph N)) (meetAtLegs_out G N).join_agreeOutside_left
    fun h => (height_of_mem_lowerGraph N h).1.not_gt hx

/-- At the middle height a stack has only points of the legs that are joined. -/
theorem exists_of_mem_outStack (hx : x ∈ (outStack G N).support) (h : x.2 = 1 / 2) :
    ∃ p ∈ W.points, x = proj ⟨p.1, 1 / 2⟩ :=
  ((meetAtLegs_out G N).support_join_subset hx).elim (fun hx => (height_of_mem_upperOut G hx).2 h)
    fun hx => (height_of_mem_lowerGraph N hx).2 h

/-- A stack has no vertex at the middle height. -/
theorem outStack_vertex_ne (v : Fin (outStack G N).numVertices) :
    ((outStack G N).vertex v).2 ≠ 1 / 2 := fun h => by
  obtain ⟨p, hp, e⟩ := exists_of_mem_outStack G N (.inl ⟨v, rfl⟩) h
  refine (meetAtLegs_out G N).vertex_join_notMem v (e ▸ ?_) (e ▸ mem_lowerGraph N hp)
  obtain ⟨e, -, -, he⟩ := exists_bottom_out G hp
  rw [upperOut, support_mapData]
  refine ⟨_, edge_mem_support G.toGraphData e ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [he]
  exact Prod.ext rfl (show max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2 by norm_num)

end Near

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] {n : ℕ} {x : Fin n → k}
  {M : List (Leg C)} {h : ℂ → Cylinder} {y : Fin n → (𝟙_ C ⟶ legsObj M)}

/-- A null combination with a fixed graph below it. -/
theorem sum_outStack_left {G : Fin n → OutGraph V W} (N : AnnulusGraph W X)
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (outStack (G i) N) = 0 := by
  have hd' := isSurfaceAut_squeezeUp.disc hd
  have hI : heightMap squeezeUp '' {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} ⊆
      {x | x.2 ∈ Ioo (3 / 4 : ℝ) 1} := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨(show (3 / 4 : ℝ) < (z.2 + 3) / 4 by linarith).trans_le (le_max_right _ _),
      max_lt h2 (by linarith)⟩
  refine sum_join_left k (fun i => meetAtLegs_out (G i) N) (fun i => rfl) (hd'.mono fun z hz =>
    ⟨(hI hz).1.trans' (by norm_num), (hI hz).2⟩) (disjoint_left.2 fun z hz hz' =>
      absurd (height_of_mem_lowerGraph N hz').1
        (not_le.2 ((hI (hd'.mapsTo.image_subset hz)).1.trans' (by norm_num))))
    (fun i => HasValue.mapData (heightMap squeezeUp).injective (hy i)) (fun i j => ?_) h0
  rw [image_comp]
  exact AgreeOutside.mapData (ha i j)

/-- A null combination with a fixed graph on top of it. -/
theorem sum_outStack_right (G : OutGraph V W) {N : Fin n → AnnulusGraph W X}
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (N i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (N i).AgreeOutside (N j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (outStack G (N i)) = 0 := by
  have hd' := isSurfaceAut_squeezeDown.disc hd
  have hI := image_squeezeDown
  refine sum_join_right k (fun i => meetAtLegs_out G (N i)) (fun i => rfl) (hd'.mono fun z hz =>
    ⟨(hI hz).1, (hI hz).2.trans (by norm_num)⟩) (disjoint_left.2 fun z hz hz' =>
      absurd (height_of_mem_upperOut G hz').1
        (not_le.2 ((hI (hd'.mapsTo.image_subset hz)).2.trans (by norm_num))))
    (fun i => HasValue.mapData (heightMap squeezeDown).injective (hy i)) (fun i j => ?_) h0
  rw [image_comp]
  exact AgreeOutside.mapData (ha i j)

end Links5.StringNet

end
