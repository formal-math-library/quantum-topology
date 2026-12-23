/-
String nets on surfaces with boundary circles, piecewise linear and topological.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Category
import Canon.Lemmas.Links5.Proofs.StringNet.MapEquiv
import Canon.Other.Proofs.QuantumInvariant.StringNet.BoundarySpace

/-!
# String nets with boundary values on the circles of a surface

A surface with parametrised boundary circles is given in two ways: by collars outside the surface,
which make room for legs, and as what is left of a surface when discs are removed. For boundary
values on the circles the piecewise-linear string nets of the first and the topological ones of the
second are isomorphic.

## Main definitions and results

* `Links5.StringNet.IsHoled`: the two descriptions are of one surface.
* `Links5.StringNet.exists_circlesEquiv`, `Links5.StringNet.circlesEquiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet (SurfaceOrientation)
open BordismPresentation.StringNets (mapData IsUnitCentral)
open FurtherTheorems.AnnularNets (Cylinder proj)
open Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w s t v u

attribute [local instance] PivotalCategoryB.toOther

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S}
  {T : Type t} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}

/-- The surface with its collars down to the ends of the legs. -/
def withCollars (c : Collars σ A) : Set S :=
  (⋃ a, c.map a '' {x | x.2 ≤ -1})ᶜ

/-- The surface with the boundary circles `c` is, by the map `f`, the surface that is left when the
discs `d` are removed. -/
structure IsHoled (c : Collars σ A) (d : Canon.StringNet.DiscFamily o A) (f : S → T) : Prop where
  /-- The map is an embedding of the surface with the ends of the legs. -/
  isEmbedding : Topology.IsEmbedding ((⋃ a, c.map a '' {x | x.2 < -1})ᶜ.domRestrict f)
  /-- It is onto what is left. -/
  image : f '' withCollars c = d.holed
  /-- It preserves the orientation. -/
  positive : ∀ g z, g z ∈ withCollars c → (topOrientation σ).IsPositiveAt g z →
    o.IsPositiveAt (f ∘ g) z
  /-- It carries collars to collars. -/
  collar : ∀ a, ∀ x : Cylinder, x.2 ∈ Icc (-1 : ℝ) 2 → f (c.map a x) = d.collar a (planeMap x)

variable {c : Collars σ A} {d : Canon.StringNet.DiscFamily o A} {f : S → T} {C : Type u}

/-- The points of a boundary value on the unit circle in a list. -/
def listed (B : Canon.StringNet.BoundaryValue Circle C) : CircleValue C :=
  (exists_isListed B).choose

theorem isListed_listed (B : Canon.StringNet.BoundaryValue Circle C) : IsListed B (listed B) :=
  (exists_isListed B).choose_spec

/-- The end of a leg on the surface that is left. -/
theorem IsHoled.apply_end (h : IsHoled c d f) (a : A) (x : ℝ × C) :
    f (c.map a ((vertical (1 / 4) (-1) x).1 1)) =
      d.circlePoint a (AddCircle.toCircle (x.1 : AddCircle (1 : ℝ))) := by
  have e : (vertical (1 / 4) (-1) x).1 1 = proj ⟨x.1, -1⟩ :=
    congrArg proj (AffineMap.lineMap_apply_one _ _)
  rw [e, h.collar a _ ⟨le_rfl, by norm_num [proj]⟩]
  refine congrArg (fun r : ℝ => d.collar a (Canon.StringNet.annulusPoint _ r)) ?_
  norm_num [proj]

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A]
  {V : A → Canon.StringNet.BoundaryValue Circle C} {W : A → CircleValue C}

/-- Every leg ends at a coloured point of a boundary circle. -/
theorem IsHoled.exists_point (h : IsHoled c d f) (hV : ∀ a, IsListed (V a) (W a))
    (i : Fin (endValue (c.value W)).size) :
    ∃ j, (d.circlesValue V).point j = f ((endValue (c.value W)).point i) ∧
      (d.circlesValue V).colour j = (endValue (c.value W)).colour i := by
  obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 (List.getElem_mem i.2)
  obtain ⟨x, hx, hp⟩ := List.mem_map.1 hp
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨e, he⟩ := hV a
  obtain ⟨j, hj⟩ := e.surjective ⟨m, hm⟩
  have hj' := he j
  simp only [hj] at hj'
  refine ⟨Fintype.equivFin (Σ a, Fin (V a).size) ⟨a, j⟩, ?_, ?_⟩
  · refine (congrArg (fun x : Σ a, Fin (V a).size => d.circlePoint x.1 ((V x.1).point x.2))
      ((Fintype.equivFin _).symm_apply_apply _)).trans ?_
    exact (congrArg (d.circlePoint a) hj'.1).trans ((h.apply_end a _).symm.trans
      (congrArg (fun p : (ℝ → S) × C => f (p.1 1)) hp))
  · refine (congrArg (fun x : Σ a, Fin (V a).size => (V x.1).colour x.2)
      ((Fintype.equivFin _).symm_apply_apply _)).trans ?_
    exact hj'.2.trans (congrArg Prod.snd hp)

/-- Every coloured point of a boundary circle is the end of a leg. -/
theorem IsHoled.exists_leg (h : IsHoled c d f) (hV : ∀ a, IsListed (V a) (W a))
    (j : Fin (d.circlesValue V).size) :
    ∃ i, (d.circlesValue V).point j = f ((endValue (c.value W)).point i) ∧
      (d.circlesValue V).colour j = (endValue (c.value W)).colour i := by
  obtain ⟨⟨a, j⟩, rfl⟩ := (Fintype.equivFin (Σ a, Fin (V a).size)).surjective j
  obtain ⟨e, he⟩ := hV a
  obtain ⟨i, hi, hp⟩ := List.getElem_of_mem (show _ ∈ c.legs W from List.mem_flatMap.2 ⟨a,
    Finset.mem_toList.2 (Finset.mem_univ a), List.mem_map_of_mem (List.getElem_mem (e j).2)⟩)
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · refine (congrArg (fun x : Σ a, Fin (V a).size => d.circlePoint x.1 ((V x.1).point x.2))
      ((Fintype.equivFin _).symm_apply_apply _)).trans ?_
    exact (congrArg (d.circlePoint a) (he j).1).trans ((h.apply_end a _).symm.trans
      (congrArg (fun p : (ℝ → S) × C => f (p.1 1)) hp.symm))
  · refine (congrArg (fun x : Σ a, Fin (V a).size => (V x.1).colour x.2)
      ((Fintype.equivFin _).symm_apply_apply _)).trans ?_
    exact (he j).2.trans (congrArg Prod.snd hp.symm)

/-- The legs end at the height `-1`. -/
theorem exists_end (c : Collars σ A) (W : A → CircleValue C) (i : Fin (endValue (c.value W)).size) :
    ∃ a, ∃ x : ℝ, (endValue (c.value W)).point i = c.map a (proj ⟨x, -1⟩) := by
  obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 (List.getElem_mem i.2)
  obtain ⟨x, -, hp⟩ := List.mem_map.1 hp
  refine ⟨a, x.1, (congrArg (fun p : (ℝ → S) × C => p.1 1) hp.symm).trans ?_⟩
  exact congrArg (fun z => c.map a (proj z)) (AffineMap.lineMap_apply_one _ _)

omit [Fintype A] in
/-- What is left is open. -/
theorem isOpen_holed [Finite A] [T2Space T] (d : Canon.StringNet.DiscFamily o A) :
    IsOpen d.holed :=
  (isClosed_iUnion_of_finite fun a => ((isCompact_closedBall 0 1).image_of_continuousOn
    ((d.continuousOn a).mono
      (Metric.closedBall_subset_closedBall one_le_two))).isClosed).isOpen_compl

/-- The map carries the ends of legs to the coloured points of the boundary circles. -/
theorem IsHoled.isNetMap [T2Space T] (h : IsHoled c d f) (hV : ∀ a, IsListed (V a) (W a)) :
    IsNetMap (topOrientation σ) (withCollars c) (endValue (c.value W)) o d.holed (d.circlesValue V)
      f where
  isOpen := (isClosed_below c (-1)).isOpen_compl
  isOpen' := isOpen_holed d
  isEmbedding := by
    have hs : withCollars c ∪ range (endValue (c.value W)).point ⊆
        (⋃ a, c.map a '' {x | x.2 < -1})ᶜ := by
      refine union_subset (compl_subset_compl.2 (iUnion_mono
        fun a => image_mono fun x (hx : x.2 < -1) => hx.le)) ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, x, hx⟩ := exists_end c W i
      rw [hx]
      exact fun hi => lt_irrefl (-1 : ℝ) ((map_mem_iUnion c (P := Iio (-1))).1 hi)
    exact h.isEmbedding.comp (.inclusion hs)
  image_eq := h.image
  positive := h.positive
  exists_point := h.exists_point hV
  exists_preimage j := (h.exists_leg hV j).imp fun _ hi => hi.1.symm

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C] [T2Space T]

omit [T2Space T] in
include k in
/-- Every piecewise-linear graph is a topological one without the ends of its legs. -/
theorem exists_openCollars (hC : IsUnitCentral C) (Γ : GraphWithLegs σ c.interior (c.value W)) :
    ∃ G : Canon.StringNet.ColouredGraph (topOrientation σ) (withCollars c) (endValue (c.value W)),
      Γ.AgreeOutside (closeData G.toGraphData) ∅ := by
  obtain ⟨F, F', O, φ, hs, -⟩ := exists_isSqueeze c W k hC
  have := σ.t2Space
  obtain ⟨G, Γ', h₁, h₂⟩ := exists_open hs Γ
  exact ⟨G, h₁ ▸ ⟨h₂.2, h₂.1⟩⟩

include k in
/-- Every piecewise-linear graph is one on the surface that is left. -/
theorem IsHoled.exists_graph (hC : IsUnitCentral C) (h : IsHoled c d f)
    (hV : ∀ a, IsListed (V a) (W a)) (Γ : GraphWithLegs σ c.interior (c.value W)) :
    ∃ G : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue V),
      (mapData f Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅ := by
  obtain ⟨G, hG⟩ := exists_openCollars k hC Γ
  obtain ⟨G', hG'⟩ := (h.isNetMap hV).exists_graph G
  exact ⟨G', BordismPresentation.StringNets.AgreeOutside.trans (mapData_agree f hG) hG'⟩

/-- **The two string-net spaces of boundary values on the circles.** -/
theorem exists_circlesEquiv (hC : IsUnitCentral C) (h : IsHoled c d f)
    (hV : ∀ a, IsListed (V a) (W a)) :
    ∃ e : SpaceWithLegs k σ c.interior (c.value W) ≃ₗ[k]
        Canon.StringNet.Space k o d.holed (d.circlesValue V),
      ∀ Γ G, (mapData f Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅ →
        e (SpaceWithLegs.mk k Γ) = Canon.StringNet.toSpace k o _ (d.circlesValue V) G := by
  obtain ⟨e, he⟩ := exists_equiv_collars (k := k) hC c W
  obtain ⟨e', he'⟩ := (h.isNetMap hV).exists_equiv k
  refine ⟨e.trans e', fun Γ G hG => ?_⟩
  obtain ⟨G', hG'⟩ := exists_openCollars k hC Γ
  exact (congrArg e' (he Γ G' hG')).trans (he' G' G
    (BordismPresentation.StringNets.AgreeOutside.trans (mapData_agree f ⟨hG'.2, hG'.1⟩) hG))

/-- The isomorphism of the two string-net spaces of boundary values on the circles. -/
def circlesEquiv (hC : IsUnitCentral C) (h : IsHoled c d f)
    (V : A → Canon.StringNet.BoundaryValue Circle C) :
    SpaceWithLegs k σ c.interior (c.value fun a => listed (V a)) ≃ₗ[k]
      Canon.StringNet.Space k o d.holed (d.circlesValue V) :=
  (exists_circlesEquiv k hC h fun a => isListed_listed (V a)).choose

theorem circlesEquiv_mk (hC : IsUnitCentral C) (h : IsHoled c d f)
    {V : A → Canon.StringNet.BoundaryValue Circle C}
    {Γ : GraphWithLegs σ c.interior (c.value fun a => listed (V a))}
    {G : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue V)}
    (hG : (mapData f Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅) :
    circlesEquiv k hC h V (SpaceWithLegs.mk k Γ) = Canon.StringNet.toSpace k _ _ _ G :=
  (exists_circlesEquiv k hC h fun a => isListed_listed (V a)).choose_spec Γ G hG

end Links5.StringNet

end
