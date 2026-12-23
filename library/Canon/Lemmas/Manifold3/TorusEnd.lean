/-
Tori parallel to an end: closed embeddings of the half-open product `T² × [0, ∞)`.
-/
import Canon.Lemmas.Manifold3.StandardTorus
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Tori parallel to an end

A torus `T` of a space `M` is parallel to an end of `M` when it is the first level of a closed
embedding of `(Circle × Circle) × [0, ∞)` into `M`; the half-line is `NNReal`.

* `Manifold3.TorusEnd.false_of_range_subset_isCompact`: such an embedding does not stay in a
  compact set; in particular a compact space has none
  (`not_exists_isClosedEmbedding_of_compactSpace`).
* `Manifold3.TorusEnd.exists_isClosedEmbedding_image_iff`: homeomorphisms carry such embeddings.
* `Manifold3.TorusEnd.exists_isClosedEmbedding_level_zero`: the level torus of `T² × ℝ` is
  parallel to an end.
* `Manifold3.TorusEnd.exists_isClosedEmbedding_peripheral`: in the complement of the core of a
  tube, the boundary torus of the tube is parallel to an end.
* `Manifold3.TorusEnd.not_exists_isClosedEmbedding_inl`: a torus of a compact summand of a
  disjoint union is not parallel to an end.
-/

open Topology Set

namespace Manifold3

namespace TorusEnd

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The half-line `[0, ∞)` is not compact. -/
instance : NoncompactSpace NNReal :=
  ⟨fun h => by
    have h' : IsCompact (range ((↑) : NNReal → ℝ)) := by
      rw [← image_univ]
      exact h.image NNReal.continuous_coe
    obtain ⟨b, hb⟩ := h'.bddAbove
    have h1 : ((⟨|b| + 1, by positivity⟩ : NNReal) : ℝ) ≤ b := hb ⟨_, rfl⟩
    have h2 : (|b| + 1 : ℝ) ≤ b := h1
    linarith [le_abs_self b]⟩

/-- The half-line `[0, ∞)` is connected. -/
instance : ConnectedSpace NNReal :=
  Subtype.connectedSpace (isConnected_Ici (a := (0 : ℝ)))

/-- A closed embedding of a non-compact space does not stay in a compact set. -/
theorem false_of_range_subset_isCompact {X : Type*} [TopologicalSpace X] [NoncompactSpace X]
    {e : X → M} (he : IsClosedEmbedding e) {K : Set M} (hK : IsCompact K) (h : range e ⊆ K) :
    False := by
  have h1 : IsCompact (range e) := hK.of_isClosed_subset he.isClosed_range h
  rw [← image_univ, ← he.isEmbedding.isCompact_iff] at h1
  exact noncompact_univ X h1

/-- A compact space contains no closed product `T² × [0, ∞)`: none of its tori is parallel to
an end. -/
theorem not_exists_isClosedEmbedding_of_compactSpace [CompactSpace M] (T : Set M) :
    ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  rintro ⟨e, he, -⟩
  exact false_of_range_subset_isCompact he isCompact_univ (subset_univ _)

/-- A homeomorphism carries the closed products `T² × [0, ∞)` that start at `T` to those that
start at the image of `T`. -/
theorem exists_isClosedEmbedding_image_iff (φ : M ≃ₜ N) (T : Set M) :
    (∃ e : (Circle × Circle) × NNReal → N, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = φ '' T) ↔
      ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  constructor
  · rintro ⟨e, he, hT⟩
    refine ⟨φ.symm ∘ e, φ.symm.isClosedEmbedding.comp he, ?_⟩
    rw [image_comp, hT, ← image_comp, φ.symm_comp_self, image_id]
  · rintro ⟨e, he, hT⟩
    exact ⟨φ ∘ e, φ.isClosedEmbedding.comp he, by rw [image_comp, hT]⟩

/-- The level torus `T² × {0}` of the open thickened torus `T² × ℝ` is parallel to an end: the
upper half `T² × [0, ∞)` is a closed product that starts at it. -/
theorem exists_isClosedEmbedding_level_zero :
    ∃ e : (Circle × Circle) × NNReal → (Circle × Circle) × ℝ, IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} = {p : (Circle × Circle) × ℝ | p.2 = 0} := by
  refine ⟨Prod.map id ((↑) : NNReal → ℝ),
    IsClosedEmbedding.id.prodMap NNReal.isClosedEmbedding_coe, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    change ((q.2 : NNReal) : ℝ) = 0
    rw [hq', NNReal.coe_zero]
  · intro hp
    have hp' : p.2 = 0 := hp
    exact ⟨(p.1, 0), rfl, Prod.ext rfl (by rw [hp']; rfl)⟩

/-- Polar coordinates on the punctured closed unit disc: the map
`((a, b), t) ↦ (a, exp (-t) * b)` is an embedding of `T² × [0, ∞)` into `S¹ × ℂ`. -/
theorem isEmbedding_shrink :
    IsEmbedding fun p : (Circle × Circle) × NNReal =>
      ((p.1.1, (Real.exp (-(p.2 : ℝ)) : ℂ) * (p.1.2 : ℂ)) : Circle × ℂ) := by
  have hσ : IsEmbedding fun p : (Circle × Circle) × NNReal =>
      ((p.1.1, (p.1.2, -(p.2 : ℝ))) : Circle × (Circle × ℝ)) := by
    refine Function.LeftInverse.isEmbedding
      (f := fun q : Circle × (Circle × ℝ) => ((q.1, q.2.1), Real.toNNReal (-q.2.2)))
      (fun p => ?_) (by fun_prop) (by fun_prop)
    refine Prod.ext rfl ?_
    change Real.toNNReal (- -(p.2 : ℝ)) = p.2
    rw [neg_neg, Real.toNNReal_coe]
  exact (IsEmbedding.id.prodMap StandardTorus.isOpenEmbedding_coe_polar.isEmbedding).comp hσ

/-- In the complement of the core `ν (S¹ × {0})` of a tube `ν`, an open embedding of `S¹ × ℂ`
into a Hausdorff space, the boundary torus `ν (S¹ × {‖w‖ = 1})` of the tube is parallel to the
end at the core: the punctured solid torus `ν (S¹ × {0 < ‖w‖ ≤ 1})` is a closed product
`T² × [0, ∞)` that starts at it. -/
theorem exists_isClosedEmbedding_peripheral [T2Space M] {ν : Circle × ℂ → M}
    (hν : IsOpenEmbedding ν) :
    ∃ e : (Circle × Circle) × NNReal → ↥(ν '' {p | p.2 = 0})ᶜ, IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} =
        {x : ↥(ν '' {p | p.2 = 0})ᶜ | (x : M) ∈ ν '' {p | ‖p.2‖ = 1}} := by
  let g : (Circle × Circle) × NNReal → Circle × ℂ := fun p =>
    (p.1.1, (Real.exp (-(p.2 : ℝ)) : ℂ) * (p.1.2 : ℂ))
  have hg : IsEmbedding g := isEmbedding_shrink
  have hnorm : ∀ p, ‖(g p).2‖ = Real.exp (-(p.2 : ℝ)) := fun p => by
    change ‖(Real.exp (-(p.2 : ℝ)) : ℂ) * (p.1.2 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hmem : ∀ p, ν (g p) ∈ (ν '' {p | p.2 = 0})ᶜ := by
    rintro p ⟨q, hq, hqp⟩
    have hq' : q.2 = 0 := hq
    have h1 := hnorm p
    rw [← hν.injective hqp, hq', norm_zero] at h1
    exact (Real.exp_pos _).ne h1
  refine ⟨fun p => ⟨ν (g p), hmem p⟩,
    ⟨(hν.isEmbedding.comp hg).codRestrict _ hmem, ?_⟩, ?_⟩
  · have hK : IsClosed (ν '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hν.continuous).isClosed
    have hrange : range (fun p => (⟨ν (g p), hmem p⟩ : ↥(ν '' {p | p.2 = 0})ᶜ)) =
        Subtype.val ⁻¹' (ν '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) := by
      refine Set.ext fun x => ⟨?_, ?_⟩
      · rintro ⟨p, rfl⟩
        refine ⟨g p, ⟨mem_univ _, ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff, hnorm]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 p.2.2)
      · rintro ⟨q, ⟨-, hq⟩, hqx⟩
        have hq0 : q.2 ≠ 0 := fun h0 => x.2 ⟨q, h0, hqx⟩
        have hq1 : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hq
        have hlog : Real.log ‖q.2‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hq1
        refine ⟨((q.1, (StandardTorus.polar.symm ⟨q.2, hq0⟩).1),
          ⟨-Real.log ‖q.2‖, neg_nonneg.2 hlog⟩), Subtype.ext ?_⟩
        change ν (g _) = x
        rw [← hqx]
        congr 1
        refine Prod.ext rfl ?_
        have h2 := congrArg Subtype.val (StandardTorus.polar.apply_symm_apply ⟨q.2, hq0⟩)
        rw [StandardTorus.coe_polar] at h2
        change (Real.exp (-(-Real.log ‖q.2‖)) : ℂ) *
          ((StandardTorus.polar.symm ⟨q.2, hq0⟩).1 : ℂ) = q.2
        rw [neg_neg]
        exact h2
    rw [hrange]
    exact hK.preimage continuous_subtype_val
  · refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      refine ⟨g p, ?_, rfl⟩
      change ‖(g p).2‖ = 1
      rw [hnorm, hp', NNReal.coe_zero, neg_zero, Real.exp_zero]
    · rintro ⟨q, hq, hqx⟩
      have hq' : ‖q.2‖ = 1 := hq
      refine ⟨((q.1, Circle.ofNormOne q.2 hq'), 0), rfl, Subtype.ext ?_⟩
      change ν (g _) = x
      rw [← hqx]
      congr 1
      refine Prod.ext rfl ?_
      change (Real.exp (-((0 : NNReal) : ℝ)) : ℂ) * (Circle.ofNormOne q.2 hq' : ℂ) = q.2
      rw [NNReal.coe_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
        Circle.coe_ofNormOne]

/-- A torus of a compact summand of a disjoint union is not parallel to an end: a closed product
`T² × [0, ∞)` is connected, so it stays in the summand, which is compact. -/
theorem not_exists_isClosedEmbedding_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] (S : Set X) :
    ¬ ∃ e : (Circle × Circle) × NNReal → X ⊕ Y, IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} = Sum.inl '' S := by
  rintro ⟨e, he, hS⟩
  have h0 : e ((1, 1), 0) ∈ range (Sum.inl : X → X ⊕ Y) :=
    image_subset_range _ S (hS ▸ ⟨((1, 1), 0), rfl, rfl⟩)
  have hsub : range e ⊆ range (Sum.inl : X → X ⊕ Y) :=
    (isPreconnected_range he.continuous).subset_isClopen isClopen_range_inl
      ⟨_, ⟨_, rfl⟩, h0⟩
  exact false_of_range_subset_isCompact he (isCompact_range continuous_inl) hsub

end TorusEnd

end Manifold3
