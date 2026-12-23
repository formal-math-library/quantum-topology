/-
The link of a circle vertex in a triangulated surface closed by discs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.LinkGluing
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.TrianglesAtEdge

/-!
# The link of a vertex on a circle

In a triangulated surface closed by discs, the link of a vertex on the side of a disc is an arc
whose two ends are the neighbours of the vertex along the circle: the darts at the vertex follow
one another around it, successive ones across a triangle, and the gap is the disc.

## Main results

* `isPLCell_link_of_disc_vertex`: the link of a circle vertex is an arc.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex PreAbstractSimplicialComplex

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : TuraevViro.DiscClosure K P v)
  {V : Type*} [Fintype V] [DecidableEq V] {D : PreAbstractSimplicialComplex V}

/-- **The link of a vertex on a circle is an arc between its neighbours along the circle.** -/
theorem isPLCell_link_of_disc_vertex {d₀ : K.Dart} {j : ι} (hd₀ : S.face d₀ = Sum.inr j)
    {f : Fin n → V} (hf : Function.Injective f)
    (hD : D.faces = (fun u => u.image f) '' (K.link {d₀.1.1}).faces) :
    Canon.Ends.IsPLCell 0 (standardRealization D).space
      ((fun w => (Pi.single (f w) 1 : V → ℝ)) '' {w | IsCircleNeighbour S d₀.1.1 w}) := by
  classical
  set x := d₀.1.1 with hx
  set g : Fin n → V → ℝ := fun w => Pi.single (f w) 1
  have hg : Function.Injective g := single_one_injective'.comp hf
  set Ze : Finset (Finset (V → ℝ)) := (linkEdges K x).image (fun e => e.image g)
  have hDmem : ∀ u, u ∈ (K.link {x}).faces ↔ u.image f ∈ D.faces := fun u => by
    rw [hD, (Finset.image_injective hf).mem_set_image]
  have hlink : ∀ e ∈ linkEdges K x, e ∈ (K.link {x}).faces := fun e he => by
    obtain ⟨hc, hxe, hm⟩ := mem_linkEdges.1 he
    exact ⟨Finset.card_pos.1 (by omega), Finset.disjoint_singleton_right.2 hxe,
      by rwa [Finset.union_comm, ← Finset.insert_eq]⟩
  have hgf : ∀ e : Finset (Fin n),
      (e.image f).image (fun v => (Pi.single v 1 : V → ℝ)) = e.image g := fun e =>
    Finset.image_image
  have hZ : ∀ e ∈ Ze, e ∈ (standardRealization D).faces ∧ e.card = 2 := by
    intro e he
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 he
    refine ⟨?_, by rw [Finset.card_image_of_injective _ hg, (mem_linkEdges.1 he').1]⟩
    rw [← hgf, (isBasisRealization_standard D).image_mem_faces_iff, ← hDmem]
    exact hlink e he'
  have hfilter : ∀ w, Ze.filter (g w ∈ ·) =
      ((linkEdges K x).filter (w ∈ ·)).image (fun e => e.image g) := by
    intro w
    rw [Finset.filter_image]
    simp [hg.mem_finset_image]
  have hcard : ∀ w, (Ze.filter (g w ∈ ·)).card = ((linkEdges K x).filter (w ∈ ·)).card :=
    fun w => by rw [hfilter, Finset.card_image_of_injective _ (Finset.image_injective hg)]
  have hout : ∀ p ∉ Set.range g, Ze.filter (p ∈ ·) = ∅ := by
    intro p hp
    refine Finset.filter_eq_empty_iff.2 fun e he hpe => hp ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hpe
    exact ⟨w, rfl⟩
  have hdeg : ∀ p, (Ze.filter (p ∈ ·)).card ≤ 2 := by
    intro p
    by_cases hp : p ∈ Set.range g
    · obtain ⟨w, rfl⟩ := hp
      rw [hcard]
      exact (card_linkEdges_filter S x w).1
    · simp [hout p hp]
  -- the walk around the vertex from one circle neighbour
  set a := (S.rot d₀).1.2
  have hrot : ∀ d : K.Dart, (S.rot d).1.1 = d.1.1 := fun d =>
    ((S.vert_eq_iff d (S.rot d)).2 ⟨1, by rw [zpow_one]⟩).symm
  have ha : IsCircleNeighbour S x a := by
    refine ⟨(S.rot d₀).swap, ⟨j, ?_⟩, Or.inr ⟨hrot d₀, rfl⟩⟩
    rw [← hd₀]
    exact (S.face_eq_iff _ _).2
      ⟨1, by simp [Equiv.Perm.mul_apply, Dart.flip_apply, Dart.swap_swap]⟩
  have hreach : ∀ (R : (V → ℝ) → (V → ℝ) → Prop),
      (∀ p q, (∃ e ∈ Ze, p ∈ e ∧ q ∈ e) → R p q) → ∀ k : ℕ,
      Relation.ReflTransGen R (g a) (g ((S.rot ^ (k + 1)) d₀).1.2) := by
    intro R hR k
    induction k with
    | zero => rw [pow_one]
    | succ k ih =>
      have hd : ((S.rot ^ (k + 1)) d₀).1.1 = x :=
        ((S.vert_eq_iff d₀ _).2 ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩).symm
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases hface : S.face ((S.rot ^ (k + 1)) d₀) with t | j'
      · have ht := triangleVertices_eq_rot S hface
        rw [hd] at ht
        refine ih.tail (hR _ _ ⟨_, Finset.mem_image_of_mem _
          (erase_mem_linkEdges (x := x) (t := t) (by simp [ht])), ?_, ?_⟩)
        all_goals refine Finset.mem_image_of_mem g (Finset.mem_erase.2 ⟨?_, by simp [ht]⟩)
        · exact fun h => ((S.rot ^ (k + 1)) d₀).2.1 (hd.trans h.symm)
        · exact fun h => (S.rot ((S.rot ^ (k + 1)) d₀)).2.1 (((hrot _).trans hd).trans h.symm)
      · rw [S.disc_vertex_inj _ d₀ j' j hface hd₀ hd]
  have hadj : ∀ (R : (V → ℝ) → (V → ℝ) → Prop),
      (∀ p q, (∃ e ∈ Ze, p ∈ e ∧ q ∈ e) → R p q) → ∀ w, x ≠ w → {x, w} ∈ K.faces →
      Relation.ReflTransGen R (g a) (g w) := by
    intro R hR w hne hw
    obtain ⟨k, hk0, -, hk⟩ :=
      ((S.vert_eq_iff d₀ ⟨(x, w), hne, hw⟩).1 rfl).exists_pow_eq''
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := hreach R hR m
    rwa [hk] at this
  have hcell := Canon.GluingSpines.isPLCell_of_path (K := standardRealization D) hZ hdeg
    (a := g a) (by rw [hcard]; exact (card_linkEdges_filter S x a).2.2 ha) (fun e he p hp => by
      obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨-, hxe, hm⟩ := mem_linkEdges.1 he'
      exact hadj _ (fun p q h => h) w (fun h => hxe (h ▸ hw))
        ((K.isRelLowerSet_faces hm).2 (Finset.insert_subset (Finset.mem_insert_self x e)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hw))) (by simp)))
  have hend : {p : V → ℝ | (Ze.filter (p ∈ ·)).card = 1} =
      g '' {w | IsCircleNeighbour S x w} := by
    ext p
    constructor
    · intro hp
      by_cases hr : p ∈ Set.range g
      · obtain ⟨w, rfl⟩ := hr
        exact ⟨w, (card_linkEdges_filter S x w).2.1 ((hcard w).symm.trans hp), rfl⟩
      · simp [hout p hr] at hp
    · rintro ⟨w, hw, rfl⟩
      exact (hcard w).trans ((card_linkEdges_filter S x w).2.2 hw)
  rw [hend] at hcell
  refine (congrArg (fun A => Canon.Ends.IsPLCell 0 A _) ?_).mpr hcell
  -- every simplex of the link lies in an opposite edge
  refine Set.Subset.antisymm (fun p hp => ?_) (iUnion₂_subset fun e he =>
    (standardRealization D).convexHull_subset_space (hZ e he).1)
  obtain ⟨s, hs, hps⟩ := mem_space_iff.1 hp
  rw [isBasisRealization_standard D, hD] at hs
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hs
  obtain ⟨hune, hux, hum⟩ := hu
  rw [Finset.disjoint_singleton_right] at hux
  obtain ⟨w, hw⟩ := hune
  obtain ⟨t, ht⟩ := exists_triangle_of_dart S
    (⟨(x, w), fun h => hux ((show x = w from h) ▸ hw), (K.isRelLowerSet_faces hum).2
      (Finset.insert_subset (by simp) (Finset.singleton_subset_iff.2 (by simp [hw]))) (by simp)⟩ :
      K.Dart)
  have hxw : x ≠ w := fun h => hux (h ▸ hw)
  have hsub : ∃ t' : K.OrdTriangle, u ⊆ triangleVertices t' ∧ x ∈ triangleVertices t' := by
    have hu3 : (u ∪ {x}).card ≤ 3 := S.card_le_three _ hum
    have hd1 : (u ∪ {x}).card = u.card + 1 := by
      rw [Finset.card_union_of_disjoint (by simpa using hux), Finset.card_singleton]
    by_cases hc : u.card = 1
    · refine ⟨t, ?_, ht (by simp)⟩
      obtain ⟨w', rfl⟩ := Finset.card_eq_one.1 hc
      obtain rfl := Finset.mem_singleton.1 hw
      exact Finset.singleton_subset_iff.2 (ht (by simp))
    · obtain ⟨t', ht'⟩ := exists_triangle_of_mem_linkEdges (mem_linkEdges.2
        ⟨show u.card = 2 by have := Finset.card_pos.2 ⟨w, hw⟩; omega, hux,
          by rwa [Finset.insert_eq, Finset.union_comm]⟩)
      exact ⟨t', ht'.symm ▸ Finset.subset_insert x u, ht'.symm ▸ Finset.mem_insert_self x u⟩
  obtain ⟨t', ht', hxt⟩ := hsub
  refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (erase_mem_linkEdges hxt), ?_⟩
  refine convexHull_mono ?_ hps
  dsimp only
  rw [hgf]
  refine Finset.coe_subset.2 (Finset.image_subset_image fun b hb => ?_)
  exact Finset.mem_erase.2 ⟨fun h => hux (h ▸ hb), ht' hb⟩

end ShortProofs.TuraevViroExtended
