/-
Graphs with inserted annulus graphs near a point.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedGraph
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertionNode
import Canon.Lemmas.Links5.Proofs.StringNet.NearImage

/-!
# Graphs with inserted annulus graphs near a point

Near each point of the surface a graph with inserted annulus graphs is the pushed graph, one of the
squeezed graphs, or the strands between them.

## Main results

* `Links5.StringNet.insertedGraph_near_inner`: the pushed graph.
* `Links5.StringNet.insertedGraph_near_node`: the strands.
* `Links5.StringNet.insertedGraph_near_outer`: the squeezed graphs.
* `Links5.StringNet.exists_of_mem_insertedGraph`: where these parts meet.
-/

open CategoryTheory MonoidalCategory Set Metric Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (mapData)
open Canon.StringNet
open Published5.StringNet (AgreeNear CircleValue)

universe t v u

variable {T : Type t} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}
  {d : DiscFamily o A}

/-- Parts of the collars are neighbourhoods. -/
theorem image_collar_mem_nhds (a : A) {z : ℂ} (hz : z ∈ annulus) {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    d.collar a '' N ∈ 𝓝 (d.collar a z) := by
  have hsub : annulus ⊆ closedAnnulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨P, hP, hPd⟩ := exists_chart_of_isPositiveAt (o := o) (V := annulus)
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    ((continuousOn_collar d a).mono hsub) (fun z hz w hw h => congrArg Prod.snd
      (injOn_collar d (mk_mem_prod (mem_univ a) (hsub hz)) (mk_mem_prod (mem_univ a) (hsub hw)) h))
    fun z hz => isPositiveAt_collar d a hz.1
  rw [← hPd]
  exact P.image_mem_nhds (hP ▸ hz) hN

variable [Fintype A] [T2Space T] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {V W : A → BoundaryValue Circle C}
  {G : ColouredGraph o d.holed (d.circlesValue V)}

attribute [local instance] PivotalCategoryB.toOther

variable {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}

omit [T2Space T] [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The points of the boundary circles are not inside the collars. -/
theorem point_notMem_collar (b : Fin (d.circlesValue W).size) (a : A) {I : Set ℝ}
    (hI : I ⊆ Ico 1 2) : (d.circlesValue W).point b ∉ d.collar a '' {z | ‖z‖ ∈ I} := by
  rintro ⟨z, hz, h⟩
  exact point_notMem_holed b (h ▸ (collar_mem_holed_iff a
    ⟨(hI hz).1, (hI hz).2.le⟩).2 (hI hz).2)

/-- **The pushed graph.** -/
theorem insertedGraph_near_inner {x : T} (hx : collarRadius d.collar x < 3 / 2) :
    AgreeNear x (mapData (collarShrink d.collar) (closeData G.toGraphData))
      (closeData (insertedGraph G F).toGraphData) := by
  have hI : {z : ℂ | ‖z‖ ∈ Icc (3 / 2 : ℝ) 2} ⊆ closedAnnulus := fun z hz =>
    ⟨le_trans (by norm_num) hz.1, hz.2⟩
  have hK : IsClosed (⋃ a, d.collar a '' {z | ‖z‖ ∈ Icc (3 / 2 : ℝ) 2}) :=
    isClosed_iUnion_of_finite fun a => (((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2
        hz.2).image_of_continuousOn ((continuousOn_collar d a).mono hI)).isClosed
  have hend : ∀ {a} {u : Circle} {τ : ℝ}, τ ∈ Icc (0 : ℝ) (1 / 2) → d.collar a (annulusPoint u τ) ∈
      ⋃ a, d.collar a '' {z | ‖z‖ ∈ Icc (3 / 2 : ℝ) 2} := fun {a u τ} hτ =>
    mem_iUnion.2 ⟨a, _, by
      rw [mem_ofPred, norm_annulusPoint _ (by linarith [hτ.2])]
      constructor <;> linarith [hτ.1, hτ.2], rfl⟩
  have := insertion_agreeOutside_inner (c := d.collar) (pos := d.circlesEnd V)
    (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F)
    (N := (⋃ a, d.collar a '' {z | ‖z‖ ∈ Icc (3 / 2 : ℝ) 2})ᶜ)
    (fun a z hz h => h (mem_iUnion.2 ⟨a, z, hz, rfl⟩)) (fun b => not_not_intro ?_)
    fun b => not_not_intro ?_
  · rw [compl_compl] at this
    refine .of_agreeOutside hK this fun h => ?_
    obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 h
    rw [collarRadius_apply (injOn_collar d) a (hI hz)] at hx
    exact hx.not_ge hz.1
  · obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
    · exact x.elim
    · rw [circlesValue_point, collarShrink_apply (injOn_collar d) x.1
        (annulusPoint_mem _ (by simp)), radialMap_annulusPoint _ _ two_pos, sub_zero,
        (innerRadius_mem (r := 1)).2.2.2]
      exact hend (by norm_num)
  · obtain ⟨x | x, rfl⟩ := (d.circlesEnd W).symm.surjective b
    · exact x.elim
    · rw [circlesValue_point]
      exact hend (by norm_num)

/-- **The squeezed graphs.** -/
theorem insertedGraph_near_outer (a : A) {z : ℂ} (hz : ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2) :
    AgreeNear (d.collar a z) (mapData (d.collar a ∘ radialMap outerRadius)
      (closeData (F a).toGraphData)) (closeData (insertedGraph G F).toGraphData) :=
  ⟨_, image_collar_mem_nhds a ⟨lt_trans (by norm_num) hz.1, hz.2⟩
    ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz), insertion_agreeOutside_outer
      (hpos := d.circlesValue_colour V) (injOn_collar d) a fun b =>
        point_notMem_collar b a fun r hr => ⟨le_trans (by norm_num) hr.1.le, hr.2⟩⟩

/-- **The strands between the graphs.** -/
theorem insertedGraph_near_node (a : A) {z : ℂ} (hz : ‖z‖ ∈ Ioo (3 / 2 : ℝ) (7 / 4))
    {P : CircleValue C} (hP : IsListed (V a) P) : AgreeNear (d.collar a z)
      (mapData (d.collar a ∘ planeMap)
        (nodeDrawing false P.points (-1 / 4) (1 / 8) (1 / 2)).toData)
      (closeData (insertedGraph G F).toGraphData) :=
  ⟨_, image_collar_mem_nhds a ⟨lt_trans (by norm_num) hz.1, hz.2.trans (by norm_num)⟩
    ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz), insertion_agreeOutside_node
      (hpos := d.circlesValue_colour V) (injOn_collar d) a hP
      (fun i => circlesValue_point ⟨a, i⟩) fun b => point_notMem_collar b a fun r hr =>
          ⟨le_trans (by norm_num) hr.1.le, hr.2.trans (by norm_num)⟩⟩

/-- **Where these parts meet** there are only points of the strands. -/
theorem exists_of_mem_insertedGraph {a : A} {z : ℂ} (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4)
    (h : d.collar a z ∈ (closeData (insertedGraph G F).toGraphData).support) :
    ∃ i, annulusPoint ((V a).point i) (2 - ‖z‖) = z := by
  have hz' : ‖z‖ ∈ Ico (1 : ℝ) 2 := by rcases hz with h | h <;> rw [h] <;> norm_num
  refine exists_of_mem_insertion (hpos := d.circlesValue_colour V) (injOn_collar d)
    (fun a z hz h => ?_) (fun b a z hz h => ?_) hz
    (fun b hb => point_notMem_collar b a (I := Ico 1 2) subset_rfl ⟨z, hz', hb.symm⟩) h
  · exact ((collar_mem_holed_iff a ⟨by rw [hz]; norm_num, hz.le⟩).1 h).ne hz
  · obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
    · exact x.elim
    · rw [circlesValue_point] at h
      obtain ⟨a', i⟩ := x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injOn_collar d (mk_mem_prod (mem_univ a')
        (annulusPoint_mem _ (by simp))) (mk_mem_prod (mem_univ a)
          ⟨by rw [hz]; norm_num, hz.le⟩) h)
      exact ⟨i, rfl⟩

end Links5.StringNet

end
