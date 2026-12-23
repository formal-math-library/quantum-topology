/-
The annulus and its two boundary circles.
-/
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Surface.Marked.Count
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The annulus

The annulus `S¹ × [0,1]` is a surface whose boundary consists of the two circles `S¹ × {0}` and
`S¹ × {1}`.

* `MarkedModel.mem_boundary_ann`: the boundary of the annulus.
* `MarkedModel.mem_connectedComponentIn_boundary_ann`: two boundary points lie in one
  boundary component exactly when they have the same height.
* `MarkedModel.forall_exists_mem_connectedComponentIn_ann_iff`: each boundary component
  meets a finite set `M` exactly when `M` has a point at height `0` and a point at height `1`.
* `MarkedModel.card_ann_pair`, `MarkedModel.coe_ann_pair_subset`: the two points `(1, 0)` and
  `(1, 1)`, one on each boundary circle.
* `MarkedModel.not_nonempty_ann_homeomorph_sphere`,
  `MarkedModel.not_nonempty_ann_homeomorph_closedBall`: the annulus is neither a sphere nor a
  disc.
-/

noncomputable section

open Set Metric

open scoped Manifold

namespace MarkedModel

/-- The annulus `S¹ × [0,1]`. -/
abbrev Ann : Type := Circle × Icc (0 : ℝ) 1

/-- The model of the annulus: the product of the model of the circle with that of `[0,1]`. -/
abbrev annModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :=
  (𝓡 1).prod (𝓡∂ 1)

/-- A point of the annulus is on its boundary exactly when its height is `0` or `1`. -/
theorem mem_boundary_ann {p : Ann} :
    p ∈ annModel.boundary Ann ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [boundary_product]
  change (_ ∧ p.2 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))) ↔ _
  simp only [mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  exact Iff.rfl

/-- Two boundary points of the annulus lie in the same component of the boundary exactly when
they have the same height. -/
theorem mem_connectedComponentIn_boundary_ann {x p : Ann} (hx : x ∈ annModel.boundary Ann) :
    p ∈ connectedComponentIn (annModel.boundary Ann) x ↔ p.2 = x.2 := by
  constructor
  · intro hp
    by_contra hne
    have hpre : IsPreconnected (Prod.snd '' connectedComponentIn (annModel.boundary Ann) x) :=
      isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn
    have hxm : x.2 ∈ Prod.snd '' connectedComponentIn (annModel.boundary Ann) x :=
      ⟨x, mem_connectedComponentIn hx, rfl⟩
    have hpm : p.2 ∈ Prod.snd '' connectedComponentIn (annModel.boundary Ann) x := ⟨p, hp, rfl⟩
    have hsub : Prod.snd '' connectedComponentIn (annModel.boundary Ann) x ⊆
        ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_boundary_ann.1 (connectedComponentIn_subset _ _ hq)
    have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
        Prod.snd '' connectedComponentIn (annModel.boundary Ann) x := by
      have hp2 := hsub hpm
      have hx2 := hsub hxm
      have h01 : (⊥ : Icc (0 : ℝ) 1) ∈ Prod.snd '' connectedComponentIn (annModel.boundary Ann) x
          ∧ (⊤ : Icc (0 : ℝ) 1) ∈ Prod.snd '' connectedComponentIn (annModel.boundary Ann) x := by
        rcases hp2 with h | h <;> rcases hx2 with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · exact ⟨h ▸ hpm, h' ▸ hxm⟩
        · exact ⟨h' ▸ hxm, h ▸ hpm⟩
        · exact absurd (h.trans h'.symm) hne
      exact hpre.Icc_subset h01.1 h01.2 ⟨Subtype.mk_le_mk.2 (by norm_num),
        Subtype.mk_le_mk.2 (by norm_num)⟩
    rcases hsub hmid with h | h
    · have := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) h
      norm_num at this
    · have := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) h
      norm_num at this
  · intro hp
    have hpre : IsPreconnected ((univ : Set Circle) ×ˢ ({x.2} : Set (Icc (0 : ℝ) 1))) :=
      isPreconnected_univ.prod isPreconnected_singleton
    refine hpre.subset_connectedComponentIn (x := x) ⟨mem_univ _, rfl⟩ ?_ ⟨mem_univ _, hp⟩
    rintro q ⟨-, hq⟩
    rw [mem_singleton_iff] at hq
    exact mem_boundary_ann.2 (hq ▸ mem_boundary_ann.1 hx)

/-- Every boundary component of the annulus meets the finite set `M` exactly when `M` has a
point at height `0` and a point at height `1`. -/
theorem forall_exists_mem_connectedComponentIn_ann_iff (M : Finset Ann) :
    (∀ x ∈ annModel.boundary Ann, ∃ p ∈ M, p ∈ connectedComponentIn (annModel.boundary Ann) x) ↔
      (∃ p ∈ M, p.2 = 0) ∧ (∃ p ∈ M, p.2 = 1) := by
  constructor
  · intro h
    have h0 : ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) ∈ annModel.boundary Ann :=
      mem_boundary_ann.2 (Or.inl rfl)
    have h1 : ((1 : Circle), (⊤ : Icc (0 : ℝ) 1)) ∈ annModel.boundary Ann :=
      mem_boundary_ann.2 (Or.inr rfl)
    obtain ⟨p, hp, hp'⟩ := h _ h0
    obtain ⟨q, hq, hq'⟩ := h _ h1
    exact ⟨⟨p, hp, (mem_connectedComponentIn_boundary_ann h0).1 hp'⟩,
      ⟨q, hq, (mem_connectedComponentIn_boundary_ann h1).1 hq'⟩⟩
  · rintro ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ x hx
    rcases mem_boundary_ann.1 hx with h | h
    · exact ⟨p, hp, (mem_connectedComponentIn_boundary_ann hx).2 (hp'.trans h.symm)⟩
    · exact ⟨q, hq, (mem_connectedComponentIn_boundary_ann hx).2 (hq'.trans h.symm)⟩

/-- The annulus is not simply connected. -/
theorem not_simplyConnectedSpace_ann : ¬ SimplyConnectedSpace Ann := fun _ =>
  Manifold3.not_simplyConnectedSpace_prod_circle (Icc (0 : ℝ) 1)
    (Homeomorph.prodComm (Icc (0 : ℝ) 1) Circle).toHomotopyEquiv.simplyConnectedSpace

/-- The annulus is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_ann_homeomorph_sphere :
    ¬ Nonempty (Ann ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Manifold3.not_nonempty_homeomorph_sphere not_simplyConnectedSpace_ann

/-- The annulus is not homeomorphic to the closed unit disc. -/
theorem not_nonempty_ann_homeomorph_closedBall :
    ¬ Nonempty (Ann ≃ₜ closedBall (0 : ℂ) 1) :=
  not_nonempty_homeomorph_closedBall not_simplyConnectedSpace_ann

open Classical in
/-- The points `(1, 0)` and `(1, 1)` of the annulus are distinct. -/
theorem card_ann_pair : ({(1, 0), (1, 1)} : Finset Ann).card = 2 := by
  rw [Finset.card_pair]
  intro h
  have h1 : (0 : ℝ) = 1 := congrArg (fun p : Ann => (p.2 : ℝ)) h
  norm_num at h1

open Classical in
/-- The points `(1, 0)` and `(1, 1)` lie on the boundary of the annulus, one on each circle. -/
theorem coe_ann_pair_subset :
    ((({(1, 0), (1, 1)} : Finset Ann)) : Set Ann) ⊆ annModel.boundary Ann := by
  intro p hp
  rw [Finset.coe_insert, Finset.coe_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_boundary_ann.2 (Or.inl rfl)
  · exact mem_boundary_ann.2 (Or.inr rfl)

end MarkedModel

end
