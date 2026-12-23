/-
The bicollars of the proofs and the official ones.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Bicollars in the proofs and officially

The proofs call a map `e : X → Y` bicollared if it extends to a topological embedding of
`X × [-1, 1]`.  The official bicollar is an open embedding of `X × ℝ` that extends `e`.

## Main results

* `Published3.Links.nonempty_bicollar_iff`: a map has an official bicollar exactly when it has a
  bicollar in the sense of the proofs whose open part is open in the space.
* `Published3.Links.isBicollared_iff`: for a map from an `n`-manifold to an `(n + 1)`-manifold,
  both without boundary, the two notions agree, by invariance of domain.
* `Published3.Links.isBicollared_and_isEmpty_bicollar`: in higher codimension they differ; a point
  of the plane has a bicollar in the sense of the proofs and no official one.
-/

namespace Published3.Links

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism of the line onto the open interval `(-1, 1)`, as a map to `[-1, 1]`. -/
private noncomputable def squeeze (t : ℝ) : Icc (-1 : ℝ) 1 :=
  ⟨Homeomorph.unitBall t, abs_le.1 (mem_ball_zero_iff.1 (Homeomorph.unitBall t).2).le⟩

private theorem isEmbedding_squeeze : IsEmbedding squeeze := by
  have h : IsEmbedding fun t : ℝ => (Homeomorph.unitBall t : ℝ) :=
    IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding
  exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h

private theorem range_squeeze :
    range squeeze = {t : Icc (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo (-1) 1} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact abs_lt.1 (mem_ball_zero_iff.1 (Homeomorph.unitBall s).2)
  · intro ht
    refine ⟨Homeomorph.unitBall.symm ⟨(t : ℝ), mem_ball_zero_iff.2 (abs_lt.2 ht)⟩, Subtype.ext ?_⟩
    change ((Homeomorph.unitBall (Homeomorph.unitBall.symm _) : Metric.ball (0 : ℝ) 1) : ℝ) = t
    rw [Homeomorph.apply_symm_apply]

private theorem coe_squeeze_zero : (squeeze 0 : ℝ) = 0 :=
  Homeomorph.coe_unitBall_apply_zero

/-- A map has an official bicollar exactly when it extends to an embedding of the product with
`[-1, 1]` that sends the product with `(-1, 1)` onto an open set. -/
theorem nonempty_bicollar_iff (e : C(X, Y)) :
    Nonempty e.Bicollar ↔ ∃ b : X × Icc (-1 : ℝ) 1 → Y, IsEmbedding b ∧
      (∀ (x : X) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → b (x, t) = e x) ∧
      IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (-1) 1}) := by
  constructor
  · rintro ⟨B⟩
    refine ⟨fun p => B.toFun (p.1, p.2),
      B.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
      fun x t ht => by simp [ht, B.zero], ?_⟩
    convert B.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage continuous_snd) using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, Ioo_subset_Icc_self hp⟩), hp, rfl⟩
  · rintro ⟨b, hb, h0, ho⟩
    have hc : IsEmbedding (b ∘ Prod.map id squeeze) :=
      hb.comp (IsEmbedding.id.prodMap isEmbedding_squeeze)
    refine ⟨⟨⟨_, hc.continuous⟩, ⟨hc, ?_⟩, fun x => h0 x _ coe_squeeze_zero⟩⟩
    convert ho
    change range (b ∘ Prod.map id squeeze) = _
    rw [range_comp, range_prodMap, range_id, range_squeeze]
    congr 1
    ext p
    simp

/-- **For a map from an `n`-manifold to an `(n + 1)`-manifold, both without boundary, being
bicollared in the sense of the proofs is the same as having an official bicollar.** -/
theorem isBicollared_iff {n : ℕ}
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin (n + 1))), y ∈ ψ.source)
    (e : C(X, Y)) : IsBicollared e ↔ Nonempty e.Bicollar := by
  constructor
  · rintro ⟨b, hb, h0⟩
    have hc : IsEmbedding (b ∘ Prod.map id squeeze) :=
      hb.comp (IsEmbedding.id.prodMap isEmbedding_squeeze)
    have hP (p : X × ℝ) :
        ∃ φ : OpenPartialHomeomorph (X × ℝ) (EuclideanSpace ℝ (Fin n) × ℝ), p ∈ φ.source := by
      obtain ⟨φ, hφ⟩ := hX p.1
      exact ⟨φ.prod (OpenPartialHomeomorph.refl ℝ), hφ, trivial⟩
    exact ⟨⟨⟨_, hc.continuous⟩, .of_continuous_injective_isOpenMap hc.continuous hc.injective
      (Brouwer.isOpenMap_of_continuous_of_injective (by simp) continuous_id Function.injective_id
        hP hY hc.continuous hc.injective), fun x => h0 x _ coe_squeeze_zero⟩⟩
  · intro h
    obtain ⟨b, hb, h0, -⟩ := (nonempty_bicollar_iff e).1 h
    exact ⟨b, hb, h0⟩

/-- **In higher codimension the two notions differ.**  A point of the plane is bicollared in the
sense of the proofs, by a segment through it, and has no official bicollar, since no open subset
of the plane is an interval. -/
theorem isBicollared_and_isEmpty_bicollar :
    IsBicollared (ContinuousMap.const Unit (0 : ℂ)) ∧
      IsEmpty (ContinuousMap.const Unit (0 : ℂ)).Bicollar := by
  refine ⟨⟨fun p => ((p.2 : ℝ) : ℂ), ?_, fun x t ht => by simp [ht]⟩, ⟨fun B => ?_⟩⟩
  · refine (Complex.isUniformEmbedding_ofReal.isEmbedding.comp IsEmbedding.subtypeVal).comp ?_
    exact (Homeomorph.punitProd (Icc (-1 : ℝ) 1)).isEmbedding
  · have hg : IsOpenEmbedding fun t : ℝ => B.toFun ((), t) :=
      B.isOpenEmbedding.comp (Homeomorph.punitProd ℝ).symm.isOpenEmbedding
    let g := hg.toOpenPartialHomeomorph _
    have ho : IsOpen ((fun z => ((g.symm z : ℝ) : ℂ)) '' g.target) :=
      Brouwer.isOpen_image_of_injOn g.open_target
        (Complex.continuous_ofReal.comp_continuousOn g.continuousOn_symm)
        fun z hz w hw h => g.symm.injOn hz hw (Complex.ofReal_injective h)
    have h0 : (0 : ℂ) ∈ (fun z => ((g.symm z : ℝ) : ℂ)) '' g.target :=
      ⟨g 0, g.map_source trivial, by simp [g.left_inv (show (0 : ℝ) ∈ g.source from trivial)]⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 ho 0 h0
    obtain ⟨z, -, hz⟩ := hs (show ((ε / 2 : ℝ) * Complex.I : ℂ) ∈ Metric.ball 0 ε by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    have h := congrArg Complex.im hz
    simp at h
    linarith

end Published3.Links
