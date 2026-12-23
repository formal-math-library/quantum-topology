/-
String nets on a cylinder with outward legs as string nets on the annulus in the plane.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OutEquiv
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.PlaneMap
import Canon.Lemmas.Links5.Proofs.StringNet.MapEquiv

/-!
# The annulus in the plane

The string nets of the annulus are drawn in the plane, between the radii `1` and `2`. They are the
string nets on the cylinder whose legs run out of it at both ends.

## Main definitions

* `Links5.StringNet.IsListed`: coloured points of the unit circle as a list.
* `Links5.StringNet.Shows`: a graph on the cylinder and one in the plane are the same.

## Main results

* `Links5.StringNet.exists_shows`: every graph with outward legs is one in the plane.
* `Links5.StringNet.exists_planeEquiv`: the string-net spaces are isomorphic.
-/

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe w v u

/-- The map to the plane preserves orientations. -/
theorem isPositiveAt_planeMap {g : ℂ → Cylinder} {z : ℂ} (hz : (g z).2 < 5)
    (hg : (topOrientation orientation).IsPositiveAt g z) :
    Canon.SurfaceOrientation.plane.IsPositiveAt (planeMap ∘ g) z := by
  obtain ⟨e, he, hze⟩ := (topOrientation orientation).exists_chart (g z) hg.1
  have hs : ∀ w ∈ e.target, proj w = e.symm w := fun w hw => by
    conv_lhs => rw [← e.right_inv hw]
    exact (show ∀ p ∈ e.source, proj (e p) = p from he) _ (e.map_target hw)
  have hw := e.map_source hze
  have hc : Continuous (planeMap ∘ proj) := continuous_planeMap.comp continuous_proj
  have hF : Canon.SurfaceOrientation.plane.IsPositiveAt (planeMap ∘ e.symm) (e (g z)) := by
    refine (Canon.SurfaceOrientation.isPositiveAt_plane hc.continuousAt
      (isPlaneOrientationPreservingAt_planeMap ?_)).congr ?_
    · exact lt_of_eq_of_lt (congrArg Prod.snd ((hs _ hw).trans (e.left_inv hze))) hz
    · filter_upwards [e.open_target.mem_nhds hw] with y hy
      exact congrArg planeMap (hs y hy)
  refine (hF.comp (f := e ∘ g) (hg.2.2 e he hze) ((e.continuousAt hze).comp hg.2.1)
    ((e.symm.isOpen_inter_preimage (isOpen_lt continuous_snd continuous_const)).mem_nhds
      ⟨hw, (congrArg Prod.snd (e.left_inv hze)).trans_lt hz⟩)
    (continuous_planeMap.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
    fun a ha b hb h => e.symm.injOn ha.1 hb.1 (injOn_planeMap ha.2 hb.2 h)).congr ?_
  filter_upwards [hg.2.1.eventually_mem (e.open_source.mem_nhds hze)] with y hy
  exact congrArg planeMap (e.left_inv hy)

variable {C : Type u}

/-- The coloured points of the unit circle are those of the list. -/
def IsListed (B : Canon.StringNet.BoundaryValue Circle C) (V : CircleValue C) : Prop :=
  ∃ e : Fin B.size ≃ Fin V.points.length, ∀ i,
    B.point i = AddCircle.toCircle (V.points[e i].1 : AddCircle (1 : ℝ)) ∧
      B.colour i = V.points[e i].2

/-- Every point of the list is one of the coloured points. -/
theorem IsListed.exists_of_mem {B : Canon.StringNet.BoundaryValue Circle C} {V : CircleValue C}
    (h : IsListed B V) {x : ℝ × C} (hx : x ∈ V.points) :
    ∃ j, B.point j = AddCircle.toCircle (x.1 : AddCircle (1 : ℝ)) ∧ B.colour j = x.2 := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨e, he⟩ := h
  obtain ⟨j, hj⟩ := e.surjective ⟨m, hm⟩
  exact ⟨j, by simpa [hj] using he j⟩

/-- The end of a vertical leg. -/
theorem vertical_one (a b : ℝ) (x : ℝ × C) : (vertical a b x).1 1 = proj ⟨x.1, b⟩ :=
  congrArg proj (AffineMap.lineMap_apply_one _ _)

/-- The end of a vertical leg in the plane. -/
theorem planeMap_vertical {a b t : ℝ} (x : ℝ × C) (ht : 3 * t = 1 + b) :
    planeMap ((vertical a b x).1 1) =
      Canon.StringNet.annulusPoint (AddCircle.toCircle (x.1 : AddCircle (1 : ℝ))) t := by
  rw [vertical_one]
  exact congrArg (Canon.StringNet.annulusPoint _) (by simp [proj, ← ht])

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B B' : Canon.StringNet.BoundaryValue Circle C} {V W : CircleValue C}

/-- The ends of the outward legs are coloured points of the annulus in the plane. -/
theorem exists_annulusPoint (hB : IsListed B V) (hB' : IsListed B' W)
    (i : Fin (endValue (outValue V W)).size) :
    ∃ j, (Canon.StringNet.annulusValue B B').point j =
        planeMap ((endValue (outValue V W)).point i) ∧
      (Canon.StringNet.annulusValue B B').colour j = (endValue (outValue V W)).colour i := by
  have key : ∀ p ∈ outLegs V W, ∃ j, (Canon.StringNet.annulusValue B B').point j =
      planeMap (p.1 1) ∧ (Canon.StringNet.annulusValue B B').colour j = p.2 := fun p hp => by
    rcases List.mem_append.1 hp with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    · obtain ⟨j, hj, hc⟩ := hB.exists_of_mem hx
      refine ⟨(Canon.StringNet.annulusEnd B B').symm (.inl j), ?_, ?_⟩
      · rw [Canon.StringNet.annulusValue_point, planeMap_vertical (t := 1) _ (by norm_num)]
        exact congrArg (Canon.StringNet.annulusPoint · 1) hj
      · rw [Canon.StringNet.annulusValue_colour]
        exact congrArg (fun X : C => (Xᘁ : C)) hc
    · obtain ⟨j, hj, hc⟩ := hB'.exists_of_mem hx
      refine ⟨(Canon.StringNet.annulusEnd B B').symm (.inr j), ?_, ?_⟩
      · rw [Canon.StringNet.annulusValue_point, planeMap_vertical (t := 0) _ (by norm_num)]
        exact congrArg (Canon.StringNet.annulusPoint · 0) hj
      · rw [Canon.StringNet.annulusValue_colour]
        exact hc
  exact key _ (List.getElem_mem i.2)

/-- All coloured points of the annulus in the plane are ends of outward legs. -/
theorem exists_outPoint (hB : IsListed B V) (hB' : IsListed B' W)
    (j : Fin (Canon.StringNet.annulusValue B B').size) :
    ∃ i, planeMap ((endValue (outValue V W)).point i) =
      (Canon.StringNet.annulusValue B B').point j := by
  have key : ∃ p ∈ outLegs V W, planeMap (p.1 1) =
      (Canon.StringNet.annulusValue B B').point j := by
    obtain ⟨j | j, rfl⟩ := (Canon.StringNet.annulusEnd B B').symm.surjective j
    · obtain ⟨e, he⟩ := hB
      refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem (e j).2)), ?_⟩
      rw [Canon.StringNet.annulusValue_point, planeMap_vertical (t := 1) _ (by norm_num)]
      exact congrArg (Canon.StringNet.annulusPoint · 1) (he j).1.symm
    · obtain ⟨e, he⟩ := hB'
      refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem (e j).2)), ?_⟩
      rw [Canon.StringNet.annulusValue_point, planeMap_vertical (t := 0) _ (by norm_num)]
      exact congrArg (Canon.StringNet.annulusPoint · 0) (he j).1.symm
  obtain ⟨p, hp, h⟩ := key
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ⟨⟨i, hi⟩, h⟩

/-- **The plane annulus** is the cylinder. -/
theorem isNetMap_planeMap (hB : IsListed B V) (hB' : IsListed B' W) :
    IsNetMap (topOrientation orientation) openCollar (endValue (outValue V W))
      Canon.SurfaceOrientation.plane Canon.StringNet.annulus (Canon.StringNet.annulusValue B B')
        planeMap where
  isOpen := isOpen_Ioo.preimage continuous_snd
  isOpen' := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  isEmbedding := by
    have := isCompact_iff_compactSpace.1 (isCompact_annulus (-1) 2)
    have hi : InjOn planeMap {x : Cylinder | x.2 ∈ Icc (-1 : ℝ) 2} :=
      injOn_planeMap.mono fun x hx => hx.2.trans_lt (by norm_num)
    refine (((continuous_planeMap.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 hi)).isEmbedding).comp (.inclusion (union_subset ?_ ?_))
    · exact fun x hx => Ioo_subset_Icc_self hx
    · rintro _ ⟨i, rfl⟩
      rcases List.mem_append.1 (List.getElem_mem i.2) with h | h <;>
        obtain ⟨x, -, hx⟩ := List.mem_map.1 h <;>
        exact mem_of_eq_of_mem ((congrArg (fun p => p.1 1) hx.symm).trans (vertical_one _ _ _))
          ⟨by norm_num [proj], by norm_num [proj]⟩
  image_eq := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := norm_planeMap (hx.2.trans (by norm_num))
      exact ⟨by rw [h]; linarith [hx.2], by rw [h]; linarith [hx.1]⟩
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
      have hw := div_ne_zero two_ne_zero hz
      have hp : planeMap (polarPoint (2 / z)) = z := by
        rw [planeMap_polarPoint hw, div_div_cancel₀ two_ne_zero]
      have h := norm_planeMap (height_polarPoint hw)
      rw [hp] at h
      exact ⟨_, ⟨by linarith, by linarith⟩, hp⟩
  positive g z hz := isPositiveAt_planeMap (hz.2.trans (by norm_num))
  exists_point := exists_annulusPoint hB hB'
  exists_preimage := exists_outPoint hB hB'

variable [Preadditive C]

/-- A graph on the annulus with outward legs and a graph on the plane annulus are the same. -/
def Shows (Γ : OutGraph V W) (G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane
    Canon.StringNet.annulus (Canon.StringNet.annulusValue B B')) : Prop :=
  (mapData planeMap Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅

/-- Every graph with outward legs is one on the plane annulus. -/
theorem exists_shows (hB : IsListed B V) (hB' : IsListed B' W) (Γ : OutGraph V W) :
    ∃ G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane Canon.StringNet.annulus
      (Canon.StringNet.annulusValue B B'), Shows Γ G := by
  obtain ⟨G, hG⟩ := exists_openOut Γ
  obtain ⟨G', hG'⟩ := (isNetMap_planeMap hB hB').exists_graph G
  exact ⟨G', AgreeOutside.trans (mapData_agree planeMap hG) hG'⟩

attribute [local instance] PivotalCategoryB.toOther

/-- **The topological space on the cylinder is that of the plane annulus.** -/
theorem exists_planeEquiv [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]
    (hB : IsListed B V) (hB' : IsListed B' W) :
    ∃ e : Canon.StringNet.Space k (topOrientation orientation) openCollar
        (endValue (outValue V W)) ≃ₗ[k] Canon.StringNet.AnnulusSpace k B B',
      ∀ G G', (mapData planeMap (closeData G.toGraphData)).AgreeOutside
        (closeData G'.toGraphData) ∅ →
          e (Canon.StringNet.toSpace k _ _ _ G) = Canon.StringNet.toSpace k _ _ _ G' :=
  (isNetMap_planeMap hB hB').exists_equiv k

end Links5.StringNet

end
