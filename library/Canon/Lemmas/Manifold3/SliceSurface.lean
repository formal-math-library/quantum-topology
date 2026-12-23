/-
Collared subsets and slices of products with the circle, as two-sided surfaces.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Topology.Separating

/-!
# Collared subsets and slices of products with the circle

Witness lemmas for surfaces in 3-manifolds that come with a product neighbourhood, all in the
namespace `Manifold3.Slice`.

* `isBicollared_of_isEmbedding_prod_real`, `isBicollared_subtypeVal_range`,
  `isBicollared_subtypeVal_range_collar`: the middle level of an embedded product `X × ℝ` is
  bicollared, as a map and as a subset.
* `isLoopContractible_of_retract`: a retract is incompressible.
* `not_isBoundaryParallelRel_empty`: a nonempty set is not parallel into an empty boundary.
* `isBicollared_univ_prod_singleton`, `not_boundsBall_univ_prod_singleton`,
  `isLoopContractible_univ_prod_singleton`, `univProdSingletonHomeomorph`: the slice `X × {u}` of
  `X × S¹` is bicollared, bounds no ball when `X` is connected and Hausdorff, is incompressible,
  and is homeomorphic to `X`.
* `isBicollared_singleton_prod_univ`, `not_boundsBall_singleton_prod_univ`,
  `isLoopContractible_singleton_prod_univ`, `singletonProdUnivHomeomorph`: the same for the slice
  `{u} × X` of `S¹ × X`.
* `levelHomeomorph`: the level `X × {a}` of `X × [0,1]` is homeomorphic to `X`.
* `boundsBall_sphere`, `nonempty_homeomorph_sphere_of_boundsBall`: the round sphere of `ℝ³`
  bounds a ball, and a set that bounds a ball is a copy of that sphere.
* `Manifold3.IsTwoSided.exists_isOpenEmbedding_real`: a compact two-sided subset is the middle
  level of an open product neighbourhood; `Manifold3.IsIrreducible.boundsBall_of_isTwoSided`: in
  an irreducible space every two-sided 2-sphere bounds a ball.
-/

open Set Topology

namespace Manifold3

namespace Slice

section Collar

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- The middle level `x ↦ c (x, 0)` of an embedded product `c : X × ℝ → M` is a bicollared
map. -/
theorem isBicollared_of_isEmbedding_prod_real {c : X × ℝ → M} (hc : IsEmbedding c) :
    Topology.IsBicollared fun x => c (x, 0) :=
  ⟨fun p => c (p.1, (p.2 : ℝ)), hc.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
    fun x t ht => by
      change c (x, (t : ℝ)) = c (x, 0)
      rw [ht]⟩

/-- The image of a bicollared map is a bicollared subset. -/
theorem isBicollared_subtypeVal_range {e : X → M} (he : IsEmbedding e)
    (h : Topology.IsBicollared e) : Topology.IsBicollared (Subtype.val : ↥(range e) → M) := by
  obtain ⟨b, hb, hb0⟩ := h
  refine ⟨fun p => b (he.toHomeomorph.symm p.1, p.2),
    hb.comp (he.toHomeomorph.symm.isEmbedding.prodMap IsEmbedding.id), fun s t ht => ?_⟩
  have h1 := hb0 (he.toHomeomorph.symm s) t ht
  have h2 : (he.toHomeomorph (he.toHomeomorph.symm s) : M) = e (he.toHomeomorph.symm s) := rfl
  rw [Homeomorph.apply_symm_apply] at h2
  exact h1.trans h2.symm

/-- The middle level of an embedded product `c : X × ℝ → M` is a bicollared subset of `M`. -/
theorem isBicollared_subtypeVal_range_collar {c : X × ℝ → M} (hc : IsEmbedding c) :
    Topology.IsBicollared (Subtype.val : ↥(range fun x => c (x, 0)) → M) :=
  isBicollared_subtypeVal_range (hc.comp (isEmbedding_prodMkLeft (0 : ℝ)))
    (isBicollared_of_isEmbedding_prod_real hc)

/-- A retract of `M` is incompressible: the retraction carries every compressing disc into the
subset without moving its boundary. -/
theorem isLoopContractible_of_retract {S : Set M} (r : M → S) (hr : Continuous r)
    (hfix : ∀ s : S, r s = s) : IsLoopContractible S := by
  intro d hd hS
  refine ⟨fun z => (r (d z) : M), continuous_subtype_val.comp (hr.comp hd.continuous), ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (r (d z)).2
  · intro z hz
    have hmem : d z ∈ S := by
      have : z ∈ d ⁻¹' S := by
        rw [hS]
        exact hz
      exact this
    exact congrArg Subtype.val (hfix ⟨d z, hmem⟩)

/-- A nonempty set is not parallel into an empty boundary. -/
theorem not_isBoundaryParallelRel_empty {S : Set M} (hS : S.Nonempty) :
    ¬ IsBoundaryParallelRel (∅ : Set M) S := by
  rintro ⟨h, -, -, h1, -⟩
  obtain ⟨s, hs⟩ := hS
  exact h1 ⟨s, hs⟩

end Collar

section Slices

variable (X : Type*) [TopologicalSpace X] (u : Circle)

/-! ### The slice `X × {u}` of `X × S¹` -/

/-- The slice `X × {u}` of `X × S¹` is bicollared. -/
theorem isBicollared_univ_prod_singleton :
    Topology.IsBicollared
      (Subtype.val : ↥((univ : Set X) ×ˢ ({u} : Set Circle)) → X × Circle) := by
  have hc : IsEmbedding fun p : X × ℝ => (p.1, u * Circle.arcMap p.2) :=
    IsEmbedding.id.prodMap
      ((Homeomorph.mulLeft u).isEmbedding.comp Circle.isOpenEmbedding_arcMap.isEmbedding)
  have h := isBicollared_subtypeVal_range_collar hc
  have hrange : (range fun x : X => (x, u * Circle.arcMap 0)) =
      (univ : Set X) ×ˢ ({u} : Set Circle) := by
    ext ⟨x, w⟩
    rw [Circle.arcMap_zero, mul_one]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨mem_univ _, (congrArg Prod.snd hy).symm⟩
    · rintro ⟨-, hw⟩
      have hw' : w = u := hw
      exact ⟨x, by rw [hw']⟩
  have key : ∀ S : Set (X × Circle), (range fun x : X => (x, u * Circle.arcMap 0)) = S →
      Topology.IsBicollared (Subtype.val : ↥S → X × Circle) := by
    rintro _ rfl
    exact h
  exact key _ hrange

/-- In the product of a connected Hausdorff space `X` with the circle, the slice `X × {u}` bounds
no ball. -/
theorem not_boundsBall_univ_prod_singleton [T2Space X] [ConnectedSpace X] :
    ¬ BoundsBall ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  rintro ⟨f, hf, hopen, himg⟩
  exact Circle.image_sphere_ne_univ_prod_singleton X u hf hopen himg

/-- The slice `X × {u}` of `X × S¹` is incompressible. -/
theorem isLoopContractible_univ_prod_singleton :
    IsLoopContractible ((univ : Set X) ×ˢ ({u} : Set Circle)) :=
  isLoopContractible_of_retract (fun p => ⟨(p.1, u), ⟨mem_univ _, rfl⟩⟩)
    (Continuous.subtype_mk (by fun_prop) _)
    (fun s => Subtype.ext (Prod.ext rfl (s.2.2 : s.1.2 = u).symm))

/-- The slice `X × {u}` of `X × S¹` is homeomorphic to `X`. -/
def univProdSingletonHomeomorph : ↥((univ : Set X) ×ˢ ({u} : Set Circle)) ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, u), ⟨mem_univ _, rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (p.2.2 : p.1.2 = u).symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The slice `X × {u}` of `X × S¹` satisfies the loop condition when every contractible simple
closed curve of `X` bounds a disc, as on a surface: the boundary circle of a compressing disc is
null-homotopic in the slice. -/
theorem isLoopIncompressible_univ_prod_singleton
    (hX : ∀ C : Set X, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible ((univ : Set X) ×ˢ ({u} : Set Circle)) :=
  (isLoopContractible_univ_prod_singleton X u).isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph (univProdSingletonHomeomorph X u) hX

/-! ### The slice `{u} × X` of `S¹ × X` -/

/-- The slice `{u} × X` of `S¹ × X` is bicollared. -/
theorem isBicollared_singleton_prod_univ :
    Topology.IsBicollared
      (Subtype.val : ↥(({u} : Set Circle) ×ˢ (univ : Set X)) → Circle × X) := by
  have hc : IsEmbedding fun p : X × ℝ => (u * Circle.arcMap p.2, p.1) :=
    (Homeomorph.prodComm X Circle).isEmbedding.comp (IsEmbedding.id.prodMap
      ((Homeomorph.mulLeft u).isEmbedding.comp Circle.isOpenEmbedding_arcMap.isEmbedding))
  have h := isBicollared_subtypeVal_range_collar hc
  have hrange : (range fun x : X => (u * Circle.arcMap 0, x)) =
      ({u} : Set Circle) ×ˢ (univ : Set X) := by
    ext ⟨w, x⟩
    rw [Circle.arcMap_zero, mul_one]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(congrArg Prod.fst hy).symm, mem_univ _⟩
    · rintro ⟨hw, -⟩
      have hw' : w = u := hw
      exact ⟨x, by rw [hw']⟩
  have key : ∀ S : Set (Circle × X), (range fun x : X => (u * Circle.arcMap 0, x)) = S →
      Topology.IsBicollared (Subtype.val : ↥S → Circle × X) := by
    rintro _ rfl
    exact h
  exact key _ hrange

/-- In the product of the circle with a connected Hausdorff space `X`, the slice `{u} × X` bounds
no ball. -/
theorem not_boundsBall_singleton_prod_univ [T2Space X] [ConnectedSpace X] :
    ¬ BoundsBall (({u} : Set Circle) ×ˢ (univ : Set X)) := by
  rintro ⟨f, hf, hopen, himg⟩
  exact Circle.image_sphere_ne_singleton_prod_univ X u hf hopen himg

/-- The slice `{u} × X` of `S¹ × X` is incompressible. -/
theorem isLoopContractible_singleton_prod_univ :
    IsLoopContractible (({u} : Set Circle) ×ˢ (univ : Set X)) :=
  isLoopContractible_of_retract (fun p => ⟨(u, p.2), ⟨rfl, mem_univ _⟩⟩)
    (Continuous.subtype_mk (by fun_prop) _)
    (fun s => Subtype.ext (Prod.ext (s.2.1 : s.1.1 = u).symm rfl))

/-- The slice `{u} × X` of `S¹ × X` is homeomorphic to `X`. -/
def singletonProdUnivHomeomorph : ↥(({u} : Set Circle) ×ˢ (univ : Set X)) ≃ₜ X where
  toFun p := p.1.2
  invFun x := ⟨(u, x), ⟨rfl, mem_univ _⟩⟩
  left_inv p := Subtype.ext (Prod.ext (p.2.1 : p.1.1 = u).symm rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The slice `{u} × X` of `S¹ × X` satisfies the loop condition when every contractible simple
closed curve of `X` bounds a disc, as on a surface. -/
theorem isLoopIncompressible_singleton_prod_univ
    (hX : ∀ C : Set X, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible (({u} : Set Circle) ×ˢ (univ : Set X)) :=
  (isLoopContractible_singleton_prod_univ X u).isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph (singletonProdUnivHomeomorph X u) hX

/-! ### The level `X × {a}` of `X × [0,1]` -/

/-- The level `X × {a}` of `X × [0,1]` is homeomorphic to `X`. -/
def levelHomeomorph (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    ↥{p : X × unitInterval | (p.2 : ℝ) = a} ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, ⟨a, ha⟩), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm p.2)))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

end Slices

section Balls

variable {M : Type*} [TopologicalSpace M]

/-! ### Sets that bound a ball -/

/-- The round unit sphere of `ℝ³` bounds the closed unit ball. -/
theorem boundsBall_sphere : BoundsBall (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, ?_, ?_⟩
  · have himage : (Subtype.val '' {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_ball_zero_iff.2 hx
      · intro hy
        exact ⟨⟨y, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hy).le⟩,
          mem_ball_zero_iff.1 hy, rfl⟩
    rw [himage]
    exact Metric.isOpen_ball
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 hx
    · intro hy
      exact ⟨⟨y, mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hy).le⟩,
        mem_sphere_zero_iff_norm.1 hy, rfl⟩

/-- A set that bounds a ball is homeomorphic to the unit sphere of `ℝ³`. -/
theorem nonempty_homeomorph_sphere_of_boundsBall {S : Set M} (h : BoundsBall S) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨f, hf, -, rfl⟩ := h
  have e₁ : {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ
      f '' {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} :=
    (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  have e₂ : {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨(x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
        mem_sphere_zero_iff_norm.2 x.2⟩
      invFun := fun y => ⟨⟨y, mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 y.2).le⟩,
        mem_sphere_zero_iff_norm.1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e₁.symm.trans e₂⟩

end Balls

end Slice

section ProductNeighbourhood

open Metric

variable {M : Type*} [TopologicalSpace M]

/-- A compact two-sided subset has an open product neighbourhood: there is an open embedding `c`
of `S × ℝ` into `M` with `c (x, 0) = x` for every point `x` of `S`. -/
theorem IsTwoSided.exists_isOpenEmbedding_real {S : Set M} (hS : IsTwoSided S)
    (hc : IsCompact S) : ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, 0) = x := by
  obtain ⟨h, hh, h0, hnhds, -⟩ := hS
  exact exists_isOpenEmbedding_real_of_bicollarNhd hc hh h0 hnhds

/-- In an irreducible space every two-sided 2-sphere bounds a ball. -/
theorem IsIrreducible.boundsBall_of_isTwoSided (hM : IsIrreducible M) {S : Set M}
    (hS : IsTwoSided S) (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : BoundsBall S := by
  have hcompact : IsCompact S := isCompact_iff_compactSpace.2 e.symm.compactSpace
  obtain ⟨c, hc, hc0⟩ := hS.exists_isOpenEmbedding_real hcompact
  have hball := hM (fun p => c (e.symm p.1, p.2))
    (hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hrange : (range fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (e.symm x, 0)) = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change c (e.symm x, 0) ∈ S
      rw [hc0]
      exact (e.symm x).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [hc0]⟩
  have hball' : BoundsBall
      (range fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (e.symm x, 0)) := hball
  rwa [hrange] at hball'

end ProductNeighbourhood

end Manifold3
