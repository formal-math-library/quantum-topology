/-
Paths between boundary circles of a two-sided surface.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold3.EssentialPaths.Proofs.OrientedAnnulus
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Paths that conjugate boundary circles

In a compact surface, two-sided in an oriented 3-manifold, a path that conjugates two disjoint
boundary circles is homotopic to an arc, because its component is an annulus, and a loop that
commutes with a boundary circle is homotopic to a loop of the circle.

## Main results

* `Manifold3.exists_homotopic_crossing`: a path from one end of an annulus to the other is homotopic
  to one that never turns back.
* `Manifold3.exists_isOpenEmbedding_annulus`: the annulus between conjugate boundary circles.
* `Manifold3.exists_homotopic_arc`, `Manifold3.exists_homotopic_map`
-/

open Set Function Topology
open scoped unitInterval

namespace Manifold3

/-- A path from one end of an annulus to the other is homotopic to one that never turns back. -/
theorem exists_homotopic_crossing {p q : Circle × I} (β : Path p q) (hp : p.2 = 0)
    (hq : q.2 = 1) : ∃ β' : Path p q, (∀ t, (β' t).2 = t) ∧ β.Homotopic β' := by
  obtain ⟨z, s⟩ := p
  obtain ⟨w, t⟩ := q
  obtain rfl : s = 0 := hp
  obtain rfl : t = 1 := hq
  obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (β.map continuous_fst).toContinuousMap x (by simp [hx])
  have hend : Circle.exp (θ 1) = w := (congrFun hθ 1).trans (congrArg Prod.fst β.target)
  let θ' : Path x (θ 1) := ⟨θ, hθ0, rfl⟩
  let ℓ : Path x (θ 1) := PathConnectedSpace.somePath _ _
  let i : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  refine ⟨((ℓ.map Circle.exp.continuous).cast hx.symm hend.symm).prod i, fun t => rfl, ?_⟩
  have h₁ : ((θ'.map Circle.exp.continuous).cast hx.symm hend.symm).Homotopic
      ((ℓ.map Circle.exp.continuous).cast hx.symm hend.symm) :=
    ((SimplyConnectedSpace.paths_homotopic θ' ℓ).map Circle.exp).pathCast hx.symm hend.symm
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h₂ : (β.map continuous_snd).Homotopic i := SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  have e : β = ((θ'.map Circle.exp.continuous).cast hx.symm hend.symm).prod
      (β.map continuous_snd) := Path.ext (funext fun t => Prod.ext (congrFun hθ t).symm rfl)
  rw [e]
  exact ⟨Path.Homotopic.prodHomotopy H₁ H₂⟩

section Component

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

private theorem mem_component {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (f : C(Y, S))
    {y₀ : Y} (h : f y₀ ∈ connectedComponent x₀) (y : Y) : f y ∈ connectedComponent x₀ :=
  connectedComponent_eq h ▸ (isPreconnected_range f.continuous).subset_connectedComponent
    (mem_range_self y₀) (mem_range_self y)

/-- Paths of a component that are homotopic in the space are homotopic in the component. -/
private theorem homotopic_of_map {x y : connectedComponent x₀} {p q : Path x y}
    (h : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)) :
    p.Homotopic q := by
  obtain ⟨H⟩ := h
  have hF := mem_component (x₀ := x₀) H.toContinuousMap (y₀ := (0, 0)) (by
    show H (0, 0) ∈ _
    rw [H.apply_zero]
    exact (p 0).2)
  exact ⟨{
    toFun := fun z => ⟨H z, hF z⟩
    map_zero_left := fun t => Subtype.ext (H.apply_zero t)
    map_one_left := fun t => Subtype.ext (H.apply_one t)
    prop' := fun t z hz => Subtype.ext (H.prop' t z hz) }⟩

end Component

section Surface

open FundamentalGroup (circleLoop)

variable {M S : Type} [TopologicalSpace M] [TopologicalSpace S] [CompactSpace S]
  (hS : TopManifold.IsTopologicalManifold 2 S) (hM : TopManifold.IsTopologicalManifold 3 M)
  (o : TopManifold.Orientation 3 M) {q : S × ℝ → M} (hq : Continuous q) (hqi : Injective q)

/-- Two circles that a path conjugates are freely homotopic. -/
private theorem homotopic_of_conj {X : Type*} [TopologicalSpace X] {c d : C(Circle, X)}
    {α : Path (c 1) (d 1)} (h : ((circleLoop c).trans α).Homotopic (α.trans (circleLoop d))) :
    c.Homotopic d := by
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap (α.trans ((circleLoop d).trans α.symm))
  refine (FundamentalGroup.homotopic_of_path_homotopic (p := circleLoop c) ?_ (fun _ => rfl)
    hℓ).trans (FundamentalGroup.homotopic_of_conj α (circleLoop d) hℓ fun _ => rfl)
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, ← h]
  simp

include hS hM o hq hqi in
/-- **Conjugate boundary circles.**  If a path between two disjoint boundary circles conjugates them
then their component is an annulus between them. -/
theorem exists_isOpenEmbedding_annulus {c d : C(Circle, S)} (hc : Injective c) (hd : Injective d)
    (hcb : range c ⊆ TopManifold.boundary 2 S) (hdb : range d ⊆ TopManifold.boundary 2 S)
    (hcd : Disjoint (range c) (range d)) (α : Path (c 1) (d 1))
    (h : ((circleLoop c).trans α).Homotopic (α.trans (circleLoop d))) :
    ∃ e : Circle × I → S, IsOpenEmbedding e ∧
      (range fun z => e (z, 0)) = range c ∧ (range fun z => e (z, 1)) = range d := by
  have := hS.locallyPathConnectedSpace
  let F : Set S := connectedComponent (c 1)
  have hFo : IsOpen F := isOpen_connectedComponent
  have : CompactSpace F :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := c 1)).isCompact
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hb : ∀ x : F, x ∈ TopManifold.boundary 2 F ↔ (x : S) ∈ TopManifold.boundary 2 S := fun x =>
    Set.ext_iff.1 (TopManifold.boundary_subtype_of_isOpen hFo) x
  have hcF := mem_component c (y₀ := 1) (mem_connectedComponent (x := c 1))
  have hα := mem_component (x₀ := c 1) α.toContinuousMap (y₀ := 0) (by
    simpa using mem_connectedComponent)
  have hdF := mem_component (x₀ := c 1) d (y₀ := 1) (by simpa using hα 1)
  let c' : C(Circle, F) := ⟨fun z => ⟨c z, hcF z⟩, by fun_prop⟩
  let d' : C(Circle, F) := ⟨fun z => ⟨d z, hdF z⟩, by fun_prop⟩
  let α₁ : Path (c' 1) (d' 1) :=
    ⟨⟨fun t => ⟨α t, hα t⟩, by fun_prop⟩, Subtype.ext α.source, Subtype.ext α.target⟩
  have h' : ((circleLoop c').trans α₁).Homotopic (α₁.trans (circleLoop d')) :=
    homotopic_of_map (by rw [Path.map_trans, Path.map_trans]; exact h)
  obtain ⟨e, he0, he1⟩ := exists_homeomorph_annulus (hS.of_isOpen hFo) hM o (c := c') (d := d')
    (q := fun p : F × ℝ => q (p.1, p.2)) (by fun_prop)
    (fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hqi h)
      exact Prod.ext (Subtype.ext h1) h2)
    (fun z w h => hc (congrArg Subtype.val h)) (fun z w h => hd (congrArg Subtype.val h))
    (range_subset_iff.2 fun z => (hb _).2 (hcb (mem_range_self z)))
    (range_subset_iff.2 fun z => (hb _).2 (hdb (mem_range_self z)))
    (disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      exact disjoint_left.1 hcd (mem_range_self z) ⟨w, congrArg Subtype.val h⟩))
    (homotopic_of_conj h')
  refine ⟨fun p => e p, hFo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, ?_⟩
  · rw [range_comp' Subtype.val fun z => e (z, 0), he0, ← range_comp]
    rfl
  · rw [range_comp' Subtype.val fun z => e (z, 1), he1, ← range_comp]
    rfl

/-- A path that starts on a compact component lies on it. -/
theorem exists_path_of_isOpenEmbedding {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [T2Space X] {e : Y → X} (he : IsOpenEmbedding e) {x y : X} (α : Path x y)
    {p q : Y} (hp : e p = x) (hq : e q = y) : ∃ β : Path p q, ∀ t, e (β t) = α t := by
  have hα : range α ⊆ range e :=
    ((isPreconnected_range α.continuous).subset_isClopen
      ⟨(isCompact_range he.continuous).isClosed, he.isOpen_range⟩ ⟨x, ⟨0, α.source⟩, ⟨p, hp⟩⟩)
  choose g hg using fun t => hα (mem_range_self t)
  exact ⟨⟨⟨g, he.isInducing.continuous_iff.2 (by simpa [Function.comp_def, hg] using α.continuous)⟩,
    he.injective (by simp [hg, hp]), he.injective (by simp [hg, hq])⟩, hg⟩

include hS hM o hq hqi in
/-- **Paths between two boundary circles.**  If a path between two disjoint boundary circles
conjugates them then it is homotopic to an arc that meets the boundary in its ends only. -/
theorem exists_homotopic_arc {c d : C(Circle, S)} (hc : Injective c) (hd : Injective d)
    (hcb : range c ⊆ TopManifold.boundary 2 S) (hdb : range d ⊆ TopManifold.boundary 2 S)
    (hcd : Disjoint (range c) (range d)) (α : Path (c 1) (d 1))
    (h : ((circleLoop c).trans α).Homotopic (α.trans (circleLoop d))) :
    ∃ α' : Path (c 1) (d 1), Injective α' ∧
      (∀ t, α' t ∈ TopManifold.boundary 2 S → t = 0 ∨ t = 1) ∧ α.Homotopic α' := by
  have := hS.t2Space
  obtain ⟨e, he, he0, he1⟩ := exists_isOpenEmbedding_annulus hS hM o hq hqi hc hd hcb hdb hcd α h
  obtain ⟨z, hz : e (z, 0) = c 1⟩ := he0.superset (mem_range_self 1)
  obtain ⟨w, hw : e (w, 1) = d 1⟩ := he1.superset (mem_range_self 1)
  obtain ⟨α₁, hα₁⟩ := exists_path_of_isOpenEmbedding he α hz hw
  obtain ⟨β, hβ, hαβ⟩ := exists_homotopic_crossing α₁ rfl rfl
  let f : C(Circle × I, S) := ⟨e, he.continuous⟩
  refine ⟨(β.map f.continuous).cast hz.symm hw.symm, fun s t h => ?_, fun t ht => ?_, ?_⟩
  · rw [← hβ s, ← hβ t, he.injective h]
  · have h2 := (TopManifold.mem_boundary_iff_of_isOpenEmbedding he _).1 ht
    rw [TopManifold.boundary_circle_prod_unitInterval, mem_ofPred_eq, hβ] at h2
    exact h2
  · have h2 : (α₁.map f.continuous).cast hz.symm hw.symm = α := Path.ext (funext hα₁)
    exact h2 ▸ (hαβ.map f).pathCast hz.symm hw.symm

include hS hM o hq hqi in
/-- **Loops that commute with a boundary circle** are homotopic to loops of the circle. -/
theorem exists_homotopic_map {c : C(Circle, S)} (hc : Injective c)
    (hcb : range c ⊆ TopManifold.boundary 2 S) (l : Path (c 1) (c 1))
    (h : ((circleLoop c).trans l).Homotopic (l.trans (circleLoop c))) :
    ∃ p : Path (1 : Circle) 1, l.Homotopic (p.map c.continuous) := by
  have := hS.locallyPathConnectedSpace
  let F : Set S := connectedComponent (c 1)
  have hFo : IsOpen F := isOpen_connectedComponent
  have : CompactSpace F :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := c 1)).isCompact
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hcF := mem_component c (y₀ := 1) (mem_connectedComponent (x := c 1))
  have hl := mem_component (x₀ := c 1) l.toContinuousMap (y₀ := 0) (by
    simpa using mem_connectedComponent)
  let c' : C(Circle, F) := ⟨fun z => ⟨c z, hcF z⟩, by fun_prop⟩
  let l' : Path (c' 1) (c' 1) :=
    ⟨⟨fun t => ⟨l t, hl t⟩, by fun_prop⟩, Subtype.ext l.source, Subtype.ext l.target⟩
  have h' : ((circleLoop c').trans l').Homotopic (l'.trans (circleLoop c')) :=
    homotopic_of_map (by rw [Path.map_trans, Path.map_trans]; exact h)
  obtain ⟨n, hn⟩ := mem_zpowers_circleClass (hS.of_isOpen hFo) hM o (c := c')
    (q := fun p : F × ℝ => q (p.1, p.2)) (by fun_prop)
    (fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hqi h)
      exact Prod.ext (Subtype.ext h1) h2)
    (fun z w h => hc (congrArg Subtype.val h))
    (range_subset_iff.2 fun z => (Set.ext_iff.1 (TopManifold.boundary_subtype_of_isOpen hFo) _).2
      (hcb (mem_range_self z)))
    (l := FundamentalGroup.fromPath (.mk l')) (by
      show _ = _
      exact Quotient.sound h')
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.circleClass (.id Circle) ^ n)
  refine ⟨p, ?_⟩
  have h1 : FundamentalGroup.map c' 1 (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk l') :=
    (congrArg (FundamentalGroup.map c' 1) hp).trans ((map_zpow _ _ n).trans hn)
  exact (Quotient.exact h1.symm : l'.Homotopic (p.map c'.continuous)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(F, S))

end Surface

end Manifold3
