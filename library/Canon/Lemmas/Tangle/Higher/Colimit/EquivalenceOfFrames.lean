import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFibre
import Canon.Lemmas.Tangle.Higher.Limit.FramePlane

/-!
# Families of tangles from frames

A family of embedded bordisms in `ℝ^M × ℝ^k`, cut in all directions, with a continuous family of
paths of frames from the vertical tangent planes to the frame of the last `k` coordinates is a
family of framed tangles: the planes of its framings are the orthogonal complements of the
frames.

## Main definitions and results

* `HigherTangle.Bridge.ofFrames B A`: the family of framed tangles.
* `HigherTangle.Bridge.ext_complPath`: families of tangles are determined by their families of
  bordisms and the complements of their planes.
-/

open ContinuousLinearMap Module

namespace HigherTangle.Bridge

open HigherBord

variable {M k l : ℕ} {K : Fin (M + k) → ℕ}

/-- The point of a family under a vector of one of its fibres. -/
def fibrePoint (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :
    Total 0 (M + k) l :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr j), s)

/-- The vector of the point under a vector is that vector. -/
theorem euclid_fibrePoint (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :
    euclid 0 (M + k) ((fibrePoint s v).1, (fibrePoint s v).2.1) = v := by
  ext a
  rcases a with a | a <;> rfl

/-- The dimension of the ambient space of a fibre. -/
theorem finrank_fibre_ambient (M k : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) =
      (0 + M) + finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
  simp

variable (B : PBordSimplex 0 k (M + k) K l)
  (A : B.M → unitInterval → EuclideanSpace ℝ (Fin k) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
  (hi : ∀ x t, Function.Injective (A x t))
  (hc : Continuous fun p : B.M × unitInterval => A p.1 p.2)
  (h0 : ∀ x : B.M, (A x 0).range = verticalPlane B.M x.1)
  (h1 : ∀ x, A x 1 = (tailIncl M k).toContinuousLinearMap)

/-- The planes of the frames on a fibre. -/
noncomputable def framePlanes (s : ExtSimplex l) (v : fibre B.M s) (t : unitInterval) :
    RealGrassmannian (0 + M) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :=
  complPlane (A ⟨fibrePoint s v.1, v.2⟩ t) (hi _ t) (finrank_fibre_ambient M k)

include hc in
/-- The planes of the frames are jointly continuous. -/
theorem continuous_framePlanes :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) × ExtSimplex l //
      q.1 ∈ fibre B.M q.2} × unitInterval => framePlanes B A hi p.1.1.2 ⟨p.1.1.1, p.1.2⟩ p.2 := by
  have hv : ∀ j, Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) × ExtSimplex l //
      q.1 ∈ fibre B.M q.2} × unitInterval => p.1.1.1 j := fun j =>
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))
  have hp : Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) × ExtSimplex l //
      q.1 ∈ fibre B.M q.2} × unitInterval =>
        ((⟨fibrePoint p.1.1.2 p.1.1.1, p.1.2⟩ : B.M), p.2) :=
    (Continuous.subtype_mk ((continuous_pi fun i => hv (Sum.inl i)).prodMk
      ((continuous_pi fun i => hv (Sum.inr i)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))) _).prodMk
          continuous_snd
  exact (continuous_complPlane hc (fun p => hi p.1 p.2) (finrank_fibre_ambient M k)).comp hp

/-- **The family of framed tangles of a family of bordisms with paths of frames.** -/
noncomputable def ofFrames : TangSimplex 0 M k K l where
  toPBordSimplex := B
  framing s := Framing.ofEuclidean
    (isSubmanifold := fun v hv => by
      obtain ⟨F, hF⟩ := exists_isLocalEquation_fibre_codim B (x := fibrePoint s v) hv rfl
      rw [euclid_fibrePoint] at hF
      exact ⟨F, hF⟩)
    (toFun := framePlanes B A hi s)
    (continuous_toFun := (continuous_framePlanes B A hi hc).comp
      (f := fun p : fibre B.M s × unitInterval =>
        ((⟨(p.1.1, s), p.1.2⟩ : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) × ExtSimplex l //
          q.1 ∈ fibre B.M q.2}), p.2))
      ((Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_const) _).prodMk continuous_snd))
    (map_zero := fun v => by
      have h := tangentSpace_fibre_bord B (x := fibrePoint s v.1) v.2
      rw [euclid_fibrePoint] at h
      rw [framePlanes, toSubmodule_complPlane, h0]
      exact congrArg Submodule.orthogonal h.symm)
    (map_one := fun v => by
      rw [framePlanes, toSubmodule_complPlane, h1]
      exact orthogonal_range_tailIncl)
  continuous_framing := continuous_framePlanes B A hi hc

/-- The complements of the planes of the family are the planes of the frames. -/
theorem complPath_ofFrames (x : (ofFrames B A hi hc h0 h1).M) (t : unitInterval) :
    (ofFrames B A hi hc h0 h1).complPath x t = RangeProjection.proj (A x t) :=
  sub_sub_cancel 1 (RangeProjection.proj (A x t))

/-- Two families of tangles with the same family of bordisms and the same complements of planes
are equal. -/
theorem ext_complPath {σ τ : TangSimplex 0 M k K l}
    (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (hP : ∀ (x : σ.M) (hx : x.1 ∈ τ.M) t, σ.complPath x t = τ.complPath ⟨x.1, hx⟩ t) : σ = τ := by
  refine TangSimplex.ext_framing h fun s v hv hv' t => ?_
  have e := hP ⟨fibrePoint s v, hv⟩ hv' t
  simp only [TangSimplex.complPath] at e
  have e1 := sub_right_injective e
  refine Subtype.ext ?_
  refine ((congrArg Subtype.val (σ.framing_congr_point s (euclid_fibrePoint s v).symm hv
    (euclid_mem_fibre (x := fibrePoint s v) hv) t)).trans e1).trans ?_
  exact congrArg Subtype.val (τ.framing_congr_point s (euclid_fibrePoint s v)
    (euclid_mem_fibre (x := fibrePoint s v) hv') hv' t)

end HigherTangle.Bridge
