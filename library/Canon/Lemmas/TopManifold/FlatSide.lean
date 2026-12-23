/-
Closed sets with a flat frontier in a manifold without boundary.
-/
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Flat sides

A set is flat at a point of its frontier when some chart carries it to a half-space there.  A
closed set flat at every point of its frontier is a manifold bounded by its frontier, so is the
closure of its complement, and the product of two such sets is again one: the corner is folded.

## Main definitions and results

* `TopManifold.IsFlatSideAt n P x`: the half-space chart.
* `TopManifold.IsFlatSideAt.closure_compl`: the other side.
* `TopManifold.isTopologicalManifold_of_flatSide`, `TopManifold.boundary_of_flatSide`: the
  manifold and its boundary.
* `TopManifold.isFlatSideAt_prod`: products with sets in a 1-manifold.
* `TopManifold.isFlatSideAt_compl_ball`, `TopManifold.isFlatSideAt_Icc`: the outside of the
  unit ball and intervals.
-/

open Set Topology

noncomputable section

namespace TopManifold

variable {n : ℕ} {N : Type*} [TopologicalSpace N]

/-- Some chart at `x` carries `P` to the upper half-space and `x` to the bounding hyperplane. -/
def IsFlatSideAt (n : ℕ) (P : Set N) (x : N) : Prop :=
  ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n) × ℝ),
    x ∈ φ.source ∧ (φ x).2 = 0 ∧ φ.IsImage P {z | 0 ≤ z.2}

/-- The upper half-space, as a product. -/
theorem setOf_le_snd : {z : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ z.2} = univ ×ˢ Ici 0 := by
  ext z
  simp

namespace IsFlatSideAt

variable {P : Set N} {x : N}

/-- The point is on the frontier. -/
theorem mem_frontier (h : IsFlatSideAt n P x) : x ∈ frontier P := by
  obtain ⟨φ, hx, h0, hP⟩ := h
  refine (hP.frontier hx).1 ?_
  rw [setOf_le_snd, frontier_univ_prod_eq, frontier_Ici]
  exact ⟨mem_univ _, h0⟩

/-- The closure of the complement is flat at the same point. -/
theorem closure_compl (h : IsFlatSideAt n P x) : IsFlatSideAt n (closure Pᶜ) x := by
  obtain ⟨φ, hx, h0, hP⟩ := h
  let σ : EuclideanSpace ℝ (Fin n) × ℝ ≃ₜ EuclideanSpace ℝ (Fin n) × ℝ :=
    (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
  refine ⟨φ.transHomeomorph σ, hx, show -(φ x).2 = 0 by rw [h0, neg_zero], fun z hz => ?_⟩
  have h' := hP.compl.closure hz
  rw [setOf_le_snd, show ((univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ))ᶜ =
      univ ×ˢ Iio (0 : ℝ) by ext; simp, closure_prod_eq, closure_univ, closure_Iio] at h'
  refine Iff.trans ?_ h'
  show 0 ≤ -(φ z).2 ↔ _
  simp

/-- Flatness only sees the set near the point. -/
theorem of_eq_near (h : IsFlatSideAt n P x) {P' U : Set N} (hU : IsOpen U) (hx : x ∈ U)
    (he : ∀ z ∈ U, z ∈ P ↔ z ∈ P') : IsFlatSideAt n P' x := by
  obtain ⟨φ, hφ, h0, hP⟩ := h
  refine ⟨φ.restrOpen U hU, ⟨hφ, hx⟩, h0, fun z hz => ?_⟩
  exact (hP hz.1).trans (he z hz.2)

/-- Flatness passes along open embeddings. -/
theorem of_isOpenEmbedding {N' : Type*} [TopologicalSpace N'] {f : N → N'}
    (hf : IsOpenEmbedding f) {Q : Set N'} (h : IsFlatSideAt n (f ⁻¹' Q) x) :
    IsFlatSideAt n Q (f x) := by
  obtain ⟨φ, hx, h0, hP⟩ := h
  refine ⟨φ.lift_openEmbedding hf, ⟨x, hx, rfl⟩,
    by rw [OpenPartialHomeomorph.lift_openEmbedding_apply]; exact h0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact hP hz

/-- The set has a half-space chart at the point, which sends it to the hyperplane. -/
theorem exists_halfSpace_chart (h : IsFlatSideAt n P x) (hx : x ∈ P) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace (n + 1)),
      (⟨x, hx⟩ : P) ∈ Φ.source ∧ (Φ ⟨x, hx⟩).1 0 = 0 := by
  obtain ⟨φ, hφ, h0, hP⟩ := h
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient (φ.transHomeomorph (consCoord n)) P
    (fun z hz => by
      show z ∈ P ↔ 0 ≤ consCoord n (φ z) 0
      rw [consCoord_apply_zero]
      exact (hP hz).symm) ⟨x, hx⟩ hφ
  exact ⟨Φ, hΦ, hΦ0.trans ((consCoord_apply_zero n (φ x)).trans h0)⟩

end IsFlatSideAt

/-- A set that is flat at its whole frontier has a flat frontier under every open embedding with
closed image. -/
theorem isFlatSideAt_image {N' : Type*} [TopologicalSpace N'] {f : N → N'}
    (hf : IsOpenEmbedding f) {P : Set N} (hfP : IsClosed (f '' P))
    (h : ∀ x ∈ frontier P, IsFlatSideAt n P x) :
    ∀ y ∈ frontier (f '' P), IsFlatSideAt n (f '' P) y := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := hfP.frontier_subset hy
  have hpre : f ⁻¹' (f '' P) = P := preimage_image_eq P hf.injective
  refine IsFlatSideAt.of_isOpenEmbedding hf ?_
  rw [hpre]
  refine h x ?_
  rw [← hpre, ← hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous]
  exact hy

section Manifold

variable {P : Set N} (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N
    (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source)
  (h : ∀ x ∈ frontier P, IsFlatSideAt n P x)

include hN in
/-- A point of `P` off its frontier has a chart into Euclidean space. -/
theorem exists_chart_of_notMem_frontier {x : P} (hx : (x : N) ∉ frontier P) :
    ∃ φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source := by
  obtain ⟨φ, hφ⟩ := hN x.1
  have hi : (x : N) ∈ interior P := by
    by_contra hi
    exact hx ⟨subset_closure x.2, hi⟩
  have : Nonempty ↥(interior P) := ⟨⟨x, hi⟩⟩
  have he : IsOpenEmbedding (Subtype.val : ↥(interior P) → N) :=
    isOpen_interior.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding (inclusion (interior_subset : interior P ⊆ P)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact isOpen_interior.preimage continuous_subtype_val⟩
  exact ⟨((he.toOpenPartialHomeomorph _).trans φ).lift_openEmbedding hj, ⟨x, hi⟩,
    ⟨mem_univ _, hφ⟩, rfl⟩

include hN h in
/-- A closed set with a flat frontier is a manifold with boundary. -/
theorem isTopologicalManifold_of_flatSide [SecondCountableTopology N] [T2Space N] :
    IsTopologicalManifold (n + 1) P := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : N) ∈ frontier P
  · obtain ⟨Φ, hΦ, h0⟩ := (h x hx).exists_halfSpace_chart x.2
    exact Or.inr ⟨⟨n.succ_ne_zero⟩, Φ, hΦ, h0⟩
  · exact Or.inl (exists_chart_of_notMem_frontier hN hx)

include hN h in
/-- Its boundary is the frontier. -/
theorem boundary_of_flatSide : boundary (n + 1) P = Subtype.val ⁻¹' frontier P := by
  ext x
  refine ⟨fun hb => ?_, fun hx => (h x hx).exists_halfSpace_chart x.2⟩
  by_contra hx
  obtain ⟨φ, hφ⟩ := exists_chart_of_notMem_frontier hN hx
  exact notMem_boundary_of_mem_source φ hφ hb

end Manifold

/-- The quadrant folded onto the half-plane. -/
def foldPlane : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 - p.2, min p.1 p.2)
  invFun w := (w.2 + max w.1 0, w.2 + max (-w.1) 0)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    rcases le_total a b with hab | hab
    · simp [hab]
    · simp [hab]
  right_inv w := by
    obtain ⟨u, v⟩ := w
    rcases le_total u 0 with hu | hu
    · simp [hu]
    · simp [hu]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The line is the Euclidean space of dimension one. -/
def euclideanLine : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

/-- **Products of sets with flat frontier have flat frontier**, the second in a 1-manifold: the
corners are folded. -/
theorem isFlatSideAt_prod {P : Set N} {L : Type*} [TopologicalSpace L] {Q : Set L}
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source)
    (hL : ∀ t : L, ∃ ψ : OpenPartialHomeomorph L (EuclideanSpace ℝ (Fin 1)), t ∈ ψ.source)
    (hP : IsClosed P) (hQ : IsClosed Q) (h : ∀ x ∈ frontier P, IsFlatSideAt n P x)
    (h' : ∀ t ∈ frontier Q, IsFlatSideAt 0 Q t) :
    ∀ z ∈ frontier (P ×ˢ Q), IsFlatSideAt (n + 1) (P ×ˢ Q) z := by
  rintro ⟨x, t⟩ hz
  rw [frontier_prod_eq, hP.closure_eq, hQ.closure_eq] at hz
  by_cases hx : x ∈ frontier P
  · obtain ⟨φ, hφ, hφ0, hφP⟩ := h x hx
    by_cases ht : t ∈ frontier Q
    · obtain ⟨ψ, hψ, hψ0, hψQ⟩ := h' t ht
      let Θ : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin 0) × ℝ) ≃ₜ
          EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
        (((Homeomorph.refl _).prodCongr (Homeomorph.uniqueProd _ ℝ)).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            ((Homeomorph.refl _).prodCongr foldPlane))).trans
          ((Homeomorph.prodAssoc _ _ _).symm.trans
            ((consCoord n).prodCongr (Homeomorph.refl ℝ)))
      refine ⟨(φ.prod ψ).transHomeomorph Θ, ⟨hφ, hψ⟩,
        show min (φ x).2 (ψ t).2 = 0 by rw [hφ0, hψ0, min_self], fun w hw => ?_⟩
      show 0 ≤ min (φ w.1).2 (ψ w.2).2 ↔ _
      exact le_min_iff.trans ((hφP hw.1).and (hψQ hw.2))
    · have hi : t ∈ interior Q := by
        rcases hz with ⟨-, h0⟩ | ⟨-, ht'⟩
        · exact absurd h0 ht
        · by_contra hi
          exact ht ⟨subset_closure ht', hi⟩
      obtain ⟨ψ, hψ⟩ := hL t
      let Θ : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin 1) ≃ₜ
          EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
        (((Homeomorph.refl _).prodCongr euclideanLine).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm ℝ ℝ)))).trans
          ((Homeomorph.prodAssoc _ _ _).symm.trans
            ((consCoord n).prodCongr (Homeomorph.refl ℝ)))
      refine ⟨(φ.prod (ψ.restrOpen _ isOpen_interior)).transHomeomorph Θ, ⟨hφ, hψ, hi⟩,
        show (φ x).2 = 0 from hφ0, fun w hw => ?_⟩
      show 0 ≤ (φ w.1).2 ↔ _
      exact (hφP hw.1).trans ⟨fun hw' => ⟨hw', interior_subset hw.2.2⟩, fun hw' => hw'.1⟩
  · rcases hz with ⟨hx', ht⟩ | ⟨hx', -⟩
    · have hi : x ∈ interior P := by
        by_contra hi
        exact hx ⟨subset_closure hx', hi⟩
      obtain ⟨φ, hφ⟩ := hN x
      obtain ⟨ψ, hψ, hψ0, hψQ⟩ := h' t ht
      let Θ : EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin 0) × ℝ) ≃ₜ
          EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
        (Homeomorph.refl _).prodCongr (Homeomorph.uniqueProd _ ℝ)
      refine ⟨((φ.restrOpen _ isOpen_interior).prod ψ).transHomeomorph Θ, ⟨⟨hφ, hi⟩, hψ⟩,
        show (ψ t).2 = 0 from hψ0, fun w hw => ?_⟩
      show 0 ≤ (ψ w.2).2 ↔ _
      exact (hψQ hw.2).trans ⟨fun hw' => ⟨interior_subset hw.1.2, hw'⟩, fun hw' => hw'.2⟩
    · exact absurd hx' hx

open Metric in
/-- The outside of the open unit ball is flat at the unit sphere. -/
theorem isFlatSideAt_compl_ball (n : ℕ) :
    ∀ v ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ,
      IsFlatSideAt n (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ v := by
  intro v hv
  rw [frontier_compl, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  have hF : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let R := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (n + 1)))
  have hfR : IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Ioi (0 : ℝ) =>
      (R.symm p : EuclideanSpace ℝ (Fin (n + 1))) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp R.symm.isOpenEmbedding
  obtain ⟨p, hp⟩ : ∃ p, (R.symm p : EuclideanSpace ℝ (Fin (n + 1))) = v :=
    ⟨R ⟨v, hv0⟩, by rw [R.symm_apply_apply]⟩
  have hnorm : ∀ q, ‖(R.symm q : EuclideanSpace ℝ (Fin (n + 1)))‖ = q.2 := fun q => by
    show ‖(q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg q.2.2.le]
  have hval : IsOpenEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have hne : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, show (0 : ℝ) < 1 by norm_num⟩⟩
  rw [← hp]
  refine IsFlatSideAt.of_isOpenEmbedding hfR
    ⟨(chartAt (EuclideanSpace ℝ (Fin n)) p.1).prod
      ((hval.toOpenPartialHomeomorph _).transHomeomorph (Homeomorph.addRight (-1 : ℝ))),
      ⟨mem_chart_source _ _, mem_univ _⟩, ?_, fun q _ => ?_⟩
  · show (p.2 : ℝ) + -1 = 0
    rw [← hnorm, hp, hv]
    norm_num
  · show 0 ≤ (q.2 : ℝ) + -1 ↔ (R.symm q : EuclideanSpace ℝ (Fin (n + 1))) ∈ (ball 0 1)ᶜ
    rw [mem_compl_iff, mem_ball_zero_iff, hnorm, not_lt]
    constructor <;> intro <;> linarith

/-- An interval is flat at its ends. -/
theorem isFlatSideAt_Icc {a b : ℝ} (hab : a < b) :
    ∀ t ∈ frontier (Icc a b), IsFlatSideAt 0 (Icc a b) t := by
  intro t ht
  rw [frontier_Icc hab.le] at ht
  have hc : ∀ (σ : ℝ ≃ₜ ℝ) (U : Set ℝ), IsOpen U → t ∈ U → σ t = 0 →
      (∀ s ∈ U, 0 ≤ σ s ↔ s ∈ Icc a b) → IsFlatSideAt 0 (Icc a b) t := fun σ U hU htU h0 h =>
    ⟨(σ.trans (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) ℝ).symm).toOpenPartialHomeomorph
      |>.restrOpen U hU, ⟨mem_univ _, htU⟩, h0, fun s hs => h s hs.2⟩
  rcases ht with rfl | rfl
  · exact hc (Homeomorph.addRight (-t)) (Iio b) isOpen_Iio hab (by simp) fun s hs => by
      simp only [Homeomorph.coe_addRight, mem_Icc, ← sub_eq_add_neg, sub_nonneg]
      exact ⟨fun h => ⟨h, (mem_Iio.1 hs).le⟩, fun h => h.1⟩
  · exact hc ((Homeomorph.neg ℝ).trans (Homeomorph.addRight t)) (Ioi a) isOpen_Ioi hab (by simp)
      fun s hs => by
      simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, Homeomorph.coe_neg, mem_Icc]
      exact ⟨fun h => ⟨(mem_Ioi.1 hs).le, by linarith⟩, fun h => by linarith [h.2]⟩

end TopManifold

end
