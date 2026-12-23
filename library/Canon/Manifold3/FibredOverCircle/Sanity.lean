/-
Tests for 3-manifolds fibred over the circle.
-/
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.FibersOverCircle.Sanity
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.Basic
import Canon.Topology.FibersOverCircle.Sanity
import Canon.Surface.Basic.Sanity

/-!
# Tests for 3-manifolds fibred over the circle

* A space is fibred over the circle exactly when it is homeomorphic to the mapping torus of a
  homeomorphism of a compact connected surface; it is then a compact connected 3-manifold, and if
  that manifold is closed, so is the fibre.
* Examples: `S¹ × F` for a compact connected surface `F`, in particular `S¹ × S²`, the three-torus,
  the solid torus and the thickened torus; the mapping torus of a reflection of the torus, which
  is not orientable.
* Non-examples: the three-sphere, the three-ball, the two-torus, the open manifold `S¹ × ℝ²`, and
  two disjoint three-tori.
* With a closed orientable fibre a fibred space has a class fibred in the sense of
  `Manifold3.FibersOverCircle`.
-/

namespace Manifold3.FibredOverCircleSanity

open Bundle Topology TopManifold

universe u

variable {N : Type u} [TopologicalSpace N]

/-- The mapping torus of a homeomorphism of a compact connected surface is fibred over the
circle. -/
theorem isFibredOverCircle_mappingTorus {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold 2 X) (hc : ConnectedSpace X) (φ : X ≃ₜ X) :
    IsFibredOverCircle (MappingTorusB φ) :=
  have := hX.t2Space
  ⟨MappingTorusB.proj φ, X, inferInstance, inferInstance, hX, hc, fun b =>
    (MappingTorusB.isPresentation_mk φ).exists_trivialization
      (fun a => MappingTorusB.proj_mk φ a.1 a.2) b⟩

/-- Being fibred over the circle is invariant under homeomorphisms. -/
theorem IsFibredOverCircle.of_homeomorph {N' : Type u} [TopologicalSpace N'] (e : N ≃ₜ N')
    (h : IsFibredOverCircle N) : IsFibredOverCircle N' := by
  obtain ⟨f, F, _, hK, hF, hc, hf⟩ := h
  refine ⟨f.comp ⟨e.symm, e.symm.continuous⟩, F, inferInstance, hK, hF, hc, fun b => ?_⟩
  obtain ⟨t, ht⟩ := hf b
  exact ⟨{ toOpenPartialHomeomorph := e.symm.toOpenPartialHomeomorph.trans t.toOpenPartialHomeomorph
           baseSet := t.baseSet
           open_baseSet := t.open_baseSet
           source_eq := by ext x; simp [t.source_eq]
           target_eq := by ext x; simp [t.target_eq]
           proj_toFun := fun x hx => by
             have hx' : e.symm x ∈ t.source := by simpa using hx
             exact t.coe_fst hx' }, ht⟩

/-- A space is fibred over the circle exactly when it is homeomorphic to the mapping torus of a
homeomorphism of a compact connected surface. -/
theorem isFibredOverCircle_iff_mappingTorus :
    IsFibredOverCircle N ↔ ∃ (X : Type u) (_ : TopologicalSpace X) (φ : X ≃ₜ X),
      CompactSpace X ∧ IsTopologicalManifold 2 X ∧ ConnectedSpace X ∧
        Nonempty (MappingTorusB φ ≃ₜ N) := by
  constructor
  · rintro ⟨f, F, _, hK, hF, hc, hf⟩
    have hf' : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := fun b => by
      obtain ⟨e, he⟩ := hf b
      obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
      exact ⟨e', he' ▸ he⟩
    obtain ⟨e, he⟩ := hf 1
    obtain ⟨x⟩ : Nonempty F := hc.toNonempty
    let x₀ : N := ((e.preimageSingletonHomeomorph he).symm x : N)
    obtain ⟨t, ht⟩ := hf (f x₀)
    obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf' x₀
    obtain ⟨g, -⟩ := MappingTorusB.exists_homeomorph_comp_mk hΦ.isPresentation
    exact ⟨f ⁻¹' {f x₀}, inferInstance, h,
      (t.preimageSingletonHomeomorph ht).symm.compactSpace,
      hF.of_homeomorph (t.preimageSingletonHomeomorph ht).symm,
      (t.preimageSingletonHomeomorph ht).symm.surjective.connectedSpace
        (t.preimageSingletonHomeomorph ht).symm.continuous, ⟨g⟩⟩
  · rintro ⟨X, _, φ, _, hX, hc, ⟨g⟩⟩
    exact IsFibredOverCircle.of_homeomorph g (isFibredOverCircle_mappingTorus hX hc φ)

/-- A space fibred over the circle is compact. -/
theorem IsFibredOverCircle.compactSpace (h : IsFibredOverCircle N) : CompactSpace N := by
  obtain ⟨X, _, φ, _, hX, -, ⟨g⟩⟩ := isFibredOverCircle_iff_mappingTorus.1 h
  have := hX.t2Space
  exact g.compactSpace

/-- A space fibred over the circle is a 3-manifold, possibly with boundary. -/
theorem IsFibredOverCircle.isTopologicalManifold (h : IsFibredOverCircle N) :
    IsTopologicalManifold 3 N := by
  obtain ⟨X, _, φ, _, hX, -, ⟨g⟩⟩ := isFibredOverCircle_iff_mappingTorus.1 h
  have := hX.t2Space
  refine IsTopologicalManifold.of_homeomorph ?_ g
  refine isTopologicalManifold_of_compactSpace fun m => ?_
  obtain ⟨a, rfl⟩ := (MappingTorusB.isPresentation_mk φ).surjective m
  obtain ⟨s, hs, hsm⟩ :=
    (MappingTorusB.isPresentation_mk φ).isCoveringMap.isLocalHomeomorph a
  obtain ⟨c, hc'⟩ := hX.exists_halfSpace_chart a.1
  let r : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm
  refine ⟨(s.symm.trans (c.prod r.toOpenPartialHomeomorph)).trans
    (halfSpaceAppend 2 1).toOpenPartialHomeomorph, ?_⟩
  rw [hsm]
  simp [s.map_source hs, s.left_inv hs, hc']

/-- A closed manifold that fibres over the circle does so with a closed surface as fibre: the
form of the notion for closed 3-manifolds. -/
theorem IsFibredOverCircle.exists_closed_fibre (h : IsFibredOverCircle N)
    (hN : IsClosedManifold 3 N) :
    ∃ (f : C(N, Circle)) (F : Type u) (_ : TopologicalSpace F),
      IsClosedManifold 2 F ∧ ConnectedSpace F ∧
        ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet := by
  obtain ⟨f, F, _, hK, hF, hc, hf⟩ := h
  refine ⟨f, F, inferInstance, isClosedManifold_iff_isTopologicalManifold.2
    ⟨hF, hK, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩, hc, hf⟩
  obtain ⟨e, he⟩ := hf 1
  obtain ⟨Φ, hΦ, h0⟩ : ((1 : Circle), x) ∈ boundary (2 + 1) (Circle × F) :=
    (mem_boundary_prod_iff' (exists_chart_circle 1) (hF.exists_halfSpace_chart x)).2 hx
  have hy : ((1 : Circle), x) ∈ e.target := e.mem_target.2 he
  have hb : e.toOpenPartialHomeomorph.symm (1, x) ∈ boundary (2 + 1) N :=
    ⟨e.toOpenPartialHomeomorph.trans Φ,
      ⟨e.toOpenPartialHomeomorph.map_target hy, by
        show e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm (1, x)) ∈ Φ.source
        rw [e.toOpenPartialHomeomorph.right_inv hy]
        exact hΦ⟩, by
      show (Φ (e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm (1, x)))).1 0 = 0
      rw [e.toOpenPartialHomeomorph.right_inv hy]
      exact h0⟩
  have h' : IsClosedManifold (2 + 1) N := hN
  rw [h'.boundary_eq_empty] at hb
  exact hb

/-- A space fibred over the circle is connected. -/
theorem IsFibredOverCircle.connectedSpace (h : IsFibredOverCircle N) : ConnectedSpace N := by
  obtain ⟨X, _, φ, -, -, hc, ⟨g⟩⟩ := isFibredOverCircle_iff_mappingTorus.1 h
  exact g.surjective.connectedSpace g.continuous

/-- The product of the circle with a compact connected surface is fibred over the circle. -/
theorem isFibredOverCircle_circle_prod {F : Type} [TopologicalSpace F] [CompactSpace F]
    (hF : IsTopologicalManifold 2 F) (hc : ConnectedSpace F) :
    IsFibredOverCircle (Circle × F) := by
  refine ⟨ContinuousMap.fst, F, inferInstance, inferInstance, hF, hc, fun b => ?_⟩
  obtain ⟨e, he⟩ := Trivialization.exists_of_homeomorph
    (proj := (Prod.fst : Circle × F → Circle)) (Homeomorph.refl (Circle × F)) fun _ => rfl
  exact ⟨e, he ▸ Set.mem_univ b⟩

/-- The solid torus, a bundle of discs, is fibred over the circle. -/
theorem isFibredOverCircle_solidTorus :
    IsFibredOverCircle (Circle × Metric.closedBall (0 : ℂ) 1) :=
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  isFibredOverCircle_circle_prod isTopologicalManifold_complexClosedBall
    (isConnected_iff_connectedSpace.1
      ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩))

/-- The thickened torus, a bundle of annuli, is fibred over the circle. -/
theorem isFibredOverCircle_thickenedTorus :
    IsFibredOverCircle ((Circle × Circle) × unitInterval) :=
  IsFibredOverCircle.of_homeomorph (Homeomorph.prodAssoc Circle Circle unitInterval).symm
    (isFibredOverCircle_circle_prod
      (isTopologicalManifold_annulus.of_homeomorph (Homeomorph.prodComm unitInterval Circle))
      inferInstance)

/-- The three-torus is fibred over the circle. -/
theorem isFibredOverCircle_threeTorus : IsFibredOverCircle (Circle × Circle × Circle) :=
  isFibredOverCircle_circle_prod isTopologicalManifold_torus inferInstance

/-- `S¹ × S²` is fibred over the circle. -/
theorem isFibredOverCircle_circle_prod_sphere :
    IsFibredOverCircle (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isFibredOverCircle_circle_prod isTopologicalManifold_sphere
    (Surface.BasicSanity.connectedSpace_of_isOfType Surface.BasicSanity.isOfType_sphere)

/-- The mapping torus of a reflection of the torus is fibred over the circle. -/
theorem isFibredOverCircle_mappingTorus_reflection :
    IsFibredOverCircle
      (MappingTorusB ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle))) :=
  isFibredOverCircle_mappingTorus isTopologicalManifold_torus inferInstance _

/-- The three-sphere is not fibred over the circle. -/
theorem not_isFibredOverCircle_sphere :
    ¬IsFibredOverCircle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro ⟨f, F, _, -, -, -, hf⟩
  have hv : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  refine Topology.not_fibersOverCircle_sphere _ hv
    ((Circle.windingNumber (f ⟨_, hv⟩)).comp (FundamentalGroup.map f ⟨_, hv⟩))
    ⟨f, fun b => ?_, fun _ => rfl⟩
  obtain ⟨e, he⟩ := hf b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
  exact ⟨e', he' ▸ he⟩

/-- The three-ball is not fibred over the circle. -/
theorem not_isFibredOverCircle_closedBall :
    ¬IsFibredOverCircle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨f, F, _, -, -, -, hf⟩
  have hv : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  refine Topology.not_fibersOverCircle_closedBall _ hv
    ((Circle.windingNumber (f ⟨_, hv⟩)).comp (FundamentalGroup.map f ⟨_, hv⟩))
    ⟨f, fun b => ?_, fun _ => rfl⟩
  obtain ⟨e, he⟩ := hf b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
  exact ⟨e', he' ▸ he⟩

/-- The two-torus is not fibred over the circle with a surface as fibre. -/
theorem not_isFibredOverCircle_twoTorus : ¬IsFibredOverCircle (Circle × Circle) := fun h =>
  absurd ((IsFibredOverCircle.isTopologicalManifold h).dim_unique isTopologicalManifold_torus)
    (by norm_num)

/-- The open manifold `S¹ × ℝ²` is not fibred over the circle: the fibre of a fibred space is
compact. -/
theorem not_isFibredOverCircle_open :
    ¬IsFibredOverCircle (Circle × EuclideanSpace ℝ (Fin 2)) := fun h =>
  have := IsFibredOverCircle.compactSpace h
  not_compactSpace_iff.2 inferInstance this

/-- Two disjoint three-tori are not fibred over the circle: the fibre is connected. -/
theorem not_isFibredOverCircle_two_threeTori :
    ¬IsFibredOverCircle (Circle × ((Circle × Circle) ⊕ (Circle × Circle))) := fun h => by
  have := IsFibredOverCircle.connectedSpace h
  have : ConnectedSpace ((Circle × Circle) ⊕ (Circle × Circle)) :=
    Prod.snd_surjective.connectedSpace (continuous_snd (X := Circle))
  have h0 := isClopen_range_inl (X := Circle × Circle) (Y := Circle × Circle) |>.eq_univ
    (Set.range_nonempty _)
  have := h0.symm ▸ Set.mem_univ (Sum.inr (1, 1) : (Circle × Circle) ⊕ (Circle × Circle))
  simp at this

/-- With an orientable fibre, a fibred space has a fibred class in the sense of
`Manifold3.FibersOverCircle`. -/
theorem exists_fibersOverCircle {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (φ : X ≃ₜ X) (m : MappingTorusB φ) :
    ∃ χ : FundamentalGroup (MappingTorusB φ) m →* Multiplicative ℤ,
      Manifold3.FibersOverCircle χ :=
  ⟨_, fibersOverCircle_mappingTorus (Surface.ChiMinusSanity.hasChiMinus_of_isOfType hX) φ m⟩

end Manifold3.FibredOverCircleSanity
