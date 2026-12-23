/-
The vertex of the lowest slice of a picture.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Halves
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceValue

/-!
# The vertex of the lowest slice

The vertices of the upper part of a sliced picture are in the upper half of the square. So the lower
half contains the vertex of the lowest slice alone, if there is one, and its half-edges go down.

## Main results

* `Links5.StringNet.exists_mem_vertices`: the vertices in the lower half.
* `Links5.StringNet.forall₂_isGermLeg`: the half-edges of the vertex of the lowest slice.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet (Segment endSegment abscissa middlePoint eventPoint passing outgoing)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {G : GraphData C S} {g : ℂ → S} {L L₀ : List (C × Bool)}
  {N : SlicedNet C L} {N₀ : SlicedNet C L₀}

/-- The vertices in the lower half are not in the upper part of the picture. -/
theorem exists_mem_vertices (hg : InjOn g unitSquare) (hp : (topData G).Presents g N)
    {P : SlicedNet.PictureVertex C → Prop}
    (hver : ∀ w ∈ N.vertices, (∃ w₀ ∈ N₀.vertices, w = w₀.squeeze) ∨ P w) {v : Fin G.numVertices}
    (hv : G.vertex v ∈ (g ∘ half) '' unitSquare) : ∃ w, P w ∧ G.vertex v = g w.point := by
  obtain ⟨z, hz, hze⟩ := hv
  obtain ⟨w, hw, hwe⟩ := hp.vertex_mem v ⟨half z, half_mem hz, hze⟩
  rcases hver w hw with ⟨w₀, hw₀, rfl⟩ | h
  · obtain ⟨-, -, -, -, htop⟩ := Collar.exists_bottom N₀
    have h1 := htop w₀ hw₀
    have h2 : SlicedNet.squeeze w₀.point ∈ unitSquare := by
      refine ⟨Ioo_subset_Icc_self h1.1, ?_, ?_⟩ <;> simp only [SlicedNet.squeeze] <;>
        linarith [h1.2.1, h1.2.2]
    have h3 := congrArg Complex.im (hg (half_mem hz) h2 (hze.trans hwe))
    rw [half_apply] at h3
    simp only [SlicedNet.squeeze] at h3
    linarith [hz.2.2, h1.2.1]
  · exact ⟨w, h, hwe⟩

/-- **The half-edges of the vertex of the lowest slice** go to the legs below. -/
theorem forall₂_isGermLeg {l m r : List (C × Bool)} {p : ℂ} (hp : p ∈ openUnitSquare)
    (he : half p = eventPoint l.length r.length 0 m.length) {f : 𝟙_ C ⟶ Canon.endsObject id m}
    {v : Fin G.numVertices} (hv : (topData G).IsPictureVertex g v
      ⟨eventPoint l.length r.length 0 m.length, m, f, outgoing l r m⟩) :
    List.Forall₂ (IsGermLeg G (g ∘ half) unitSquare) (G.halfEdges v)
      (m.mapIdx fun i a => lowLeg (l.length + m.length + r.length) (l.length + i) a) := by
  obtain ⟨-, hm, -, hg⟩ := hv
  have hm' : ((G.halfEdges v).map fun a => (G.colour a.1, a.2)) = m := hm
  have hlen : (G.halfEdges v).length = m.length := by rw [← hm', List.length_map]
  refine List.forall₂_iff_get.2 ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
  have hi : i < m.length := hlen ▸ h₁
  obtain ⟨a, φ, ha, ⟨-, -, hcon, hI, hφ⟩, hend⟩ := hg ⟨i, hi⟩
  obtain rfl : (G.halfEdges v)[i] = a :=
    Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans ha)
  have hc : m[i] = (G.colour (G.halfEdges v)[i].1, (G.halfEdges v)[i].2) := by
    have := (List.getElem_of_eq hm' (by simpa using h₁)).symm
    simpa using this
  have hpath : ∀ u, (outgoing l r m ⟨i, hi⟩).path u = half ((endSegment p (SlicedNet.bottomPoint
      (l.length + m.length + r.length) (l.length + i)) m[i]).path u) := fun u => by
    rw [half_path, he, half_bottomPoint]
    rfl
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (endSegment p (SlicedNet.bottomPoint
      (l.length + m.length + r.length) (l.length + i)) m[i]).path u ∈ unitSquare := fun u hu =>
    endSegment_path_mem (interior_subset (interior_unitSquare ▸ hp))
      ⟨Ioo_subset_Icc_self (Collar.abscissa_mem (by omega)), le_rfl, zero_le_one⟩ _ hu
  simp only [List.get_eq_getElem, List.getElem_mapIdx]
  refine ⟨hc, ?_⟩
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hq : ∀ b : Bool, b = m[i].2 → (endSegment p (SlicedNet.bottomPoint
      (l.length + m.length + r.length) (l.length + i)) m[i]).path (cond b 1 0) =
        SlicedNet.bottomPoint (l.length + m.length + r.length) (l.length + i) := by
    rintro _ rfl
    rw [endSegment_path]
    cases m[i].2 <;> simp
  have hφ' : ∀ u ∈ Icc (0 : ℝ) 1, G.edge (G.halfEdges v)[i].1 (φ u) = g (half ((endSegment p
      (SlicedNet.bottomPoint (l.length + m.length + r.length) (l.length + i)) m[i]).path u)) :=
    fun u hu => (hφ u hu).trans (congrArg g (hpath u))
  clear hφ hpath ha
  generalize (G.halfEdges v)[i] = a at *
  obtain ⟨e, _ | _⟩ := a
  · have hq := hq false (congrArg Prod.snd hc).symm
    refine ⟨1 - φ 0, ⟨sub_nonneg.2 (hI h0).2, sub_le_self _ (hI h0).1⟩, ?_, ?_⟩
    · refine (congrArg (G.edge e) (sub_sub_cancel 1 (φ 0))).trans ((hφ' 0 h0).trans ?_)
      exact congrArg (g ∘ half) hq
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, hut⟩ := intermediate_value_Icc zero_le_one hcon
        (show 1 - t ∈ Icc (φ 0) (φ 1) from ⟨by linarith [ht.2], by
          rw [show φ 1 = 1 from hend]
          linarith [ht.1]⟩)
      exact ⟨_, hmem u hu, (hφ' u hu).symm.trans (congrArg (G.edge e) hut)⟩
  · have hq := hq true (congrArg Prod.snd hc).symm
    refine ⟨φ 1, hI h1, (hφ' 1 h1).trans (congrArg (g ∘ half) hq), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc zero_le_one hcon
      (show t ∈ Icc (φ 0) (φ 1) from ⟨(show φ 0 = 0 from hend).trans_le ht.1, ht.2⟩)
    exact ⟨_, hmem u hu, (hφ' u hu).symm.trans (congrArg (G.edge e) hut)⟩

end Links5.StringNet
