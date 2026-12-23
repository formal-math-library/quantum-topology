/-
The model triangle as a band model, and the values of the images of simple arcs.
-/
import Canon.Lemmas.Skein.SLnTriangle.ArcValue
import Canon.Lemmas.Skein.SLnTriangle.BandMap
import Canon.Lemmas.Skein.SLnTriangle.HalfPlaneModel
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.ModelTriangle

/-!
# The band model of the triangle

The model triangle is embedded in the half-plane with its sides `0`, `1` and `2` over the
intervals of the bands `π`, `0` and `-π`.  A band map of any surface carries a simple arc
between two boundary sets in different bands to a simple arc of the half-plane whose end in the
higher band is higher on the wall and higher in height.

## Main definitions and results

* `Skein.SLnTriangle.sideBand`, `Skein.SLnTriangle.exists_isBandModel`: the model triangle.
* `Skein.SLnTriangle.IsBandModel.isSimpleArc_pushWeb`: images of simple arcs are simple arcs.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnTriangle

universe u

/-- The band of each side of the model triangle. -/
def sideBand : Fin 3 → ℝ := ![Real.pi, 0, -Real.pi]

/-- Different bands differ by at least `π`. -/
theorem bandValue_add_pi_le {s t : ℝ} (h : bandValue s < bandValue t) :
    bandValue s + Real.pi ≤ bandValue t := by
  have hp := Real.pi_pos
  revert h
  unfold bandValue
  split_ifs <;> intro h <;> linarith

open Surface in
/-- **The model triangle is a band model**, with its side `k` over the band `sideBand k`. -/
theorem exists_isBandModel : ∃ ι : ModelTriangle.{u} → EuclideanHalfSpace 2,
    IsBandModel ModelTriangle.orientation ι ∧
      ∀ x ∈ (𝓡∂ 2).boundary ModelTriangle.{u}, ∀ k,
        x ∈ ModelTriangle.triangulation.edgeSet k ↔ bandValue ((ι x).1 1) = sideBand k := by
  set τ := ModelTriangle.triangulation.{u}
  have hside : Injective fun p : Unit × Fin 3 => τ.side p.1 p.2 := fun p q h => Prod.ext rfl h
  obtain ⟨U, r, ι, hU, hsum, hι, hinj, hpres, hbd, h2, h1, h0, hcov⟩ :=
    ModelTriangle.isSmooth_triangulation.exists_halfPlaneModel hside ()
  have hr : ∀ x, (r x : ModelTriangle.{u}) = x := fun x => by
    obtain ⟨f, y, rfl⟩ := τ.exists_faceMap_eq x
    have hy : τ.faceMap f y ∈ (U : Set _) := hU ▸ mem_range_self y
    exact congrArg Subtype.val (hsum.leftInverse ⟨_, hy⟩)
  have hb : ∀ x, x ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ↔ r x ∈ (𝓡∂ 2).boundary U := fun x => by
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
      Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
    have := not_congr (isPlanarAt_subtype_iff U.isOpen (x := r x))
    simpa only [hr, mem_ofPred_eq] using this
  have hval : ∀ x k, x ∈ τ.edgeSet k → bandValue ((ι (r x)).1 1) = sideBand k := fun x k hx => by
    have hx' : (r x : ModelTriangle.{u}) ∈ τ.edgeSet k := by rwa [hr]
    fin_cases k
    · have := h0 _ hx'
      simp [sideBand, bandValue, not_lt.2 this.le, not_lt.2 (by linarith : (-1 : ℝ) ≤ _)]
    · obtain ⟨ha, hb⟩ := h1 _ hx'
      simp [sideBand, bandValue, not_lt.2 ha.le, hb]
    · simp [sideBand, bandValue, h2 _ hx']
  have hne : Injective sideBand := by
    have hp := Real.pi_pos
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sideBand, hp.ne'] <;> linarith
  have hcover : ∀ x ∈ (𝓡∂ 2).boundary ModelTriangle.{u}, ∃ k, x ∈ τ.edgeSet k := fun x hx => by
    obtain ⟨k, hk⟩ := hcov _ ((hb x).1 hx)
    exact ⟨k, by rwa [hr] at hk⟩
  have hiff : ∀ x ∈ (𝓡∂ 2).boundary ModelTriangle.{u}, ∀ k,
      x ∈ τ.edgeSet k ↔ bandValue ((ι (r x)).1 1) = sideBand k := fun x hx k => by
    refine ⟨hval x k, fun h => ?_⟩
    obtain ⟨j, hj⟩ := hcover x hx
    rwa [← hne ((hval x j hj).symm.trans h)]
  refine ⟨ι ∘ r, ⟨hι.comp hsum.contMDiff_retraction, fun x => ?_, fun x y h => ?_,
    fun x => ?_, fun x hx => ?_, fun x hx y hy h => ?_⟩, hiff⟩
  · refine Manifold.Orientation.PreservesAt.comp (hpres (r x)) ?_
      ((hι _).mdifferentiableAt (by simp))
      ((hsum.contMDiff_retraction x).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U → _))
      (ModelTriangle.orientation.restrictOpens_preserves U (r x)) ?_
      ((hsum.contMDiff _).mdifferentiableAt (by simp))
      ((hsum.contMDiff_retraction x).mdifferentiableAt (by simp))
    rw [show (Subtype.val : U → _) ∘ r = id from funext hr]
    exact Manifold.Orientation.Preserves.id _ x
  · exact (hr x).symm.trans ((congrArg Subtype.val (hinj h)).trans (hr y))
  · rw [hb, ← hbd, mem_boundary_iff]
    rfl
  · have hxb : x ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
      rw [hb, ← hbd, mem_boundary_iff]
      exact hx
    obtain ⟨k, hk⟩ := hcov _ ((hb x).1 hxb)
    simp only [comp_apply]
    fin_cases k
    · exact ⟨(h0 _ hk).ne', (by linarith [h0 _ hk] : (-1 : ℝ) < _).ne'⟩
    · exact ⟨(h1 _ hk).2.ne, (h1 _ hk).1.ne'⟩
    · exact ⟨(by linarith [h2 _ hk] : _ < (0 : ℝ)).ne, (h2 _ hk).ne⟩
  · obtain ⟨k, hk⟩ := hcover x hx
    have hk' : y ∈ τ.edgeSet k := (hiff y hy k).2 (h.symm.trans (hval x k hk))
    have hbe : τ.IsBoundaryEdge k := IdealTriangulation.isBoundaryEdge_of_injective hside k
    refine connectedComponentIn_eq ?_
    exact IsPreconnected.subset_connectedComponentIn
      (IdealTriangulation.isPreconnected_edgeSet_of_isBoundaryEdge hbe) hk
      (fun z hz => τ.mem_boundary_iff.2 ⟨k, hbe, hz⟩) hk'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {ι : S → EuclideanHalfSpace 2} {g : S → ℝ} {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}
  {W : FramedWeb I S n} {A B : Set S} {s t : Fin n}

namespace IsBandModel

variable (hι : IsBandModel o ι)

omit [FiniteDimensional ℝ E] in
include hι in
/-- The differential of a band map keeps upward vertical vectors upward vertical. -/
theorem mfderiv_bandMap_vertical (hg : IsBandHeight I ι g) (p : S × ℝ) (c : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (bandMap ι g) p ((0 : E), c))
      ((0 : EuclideanSpace ℝ (Fin 2)), 1 / (1 + p.2 ^ 2) * c) := by
  have hd := ((hι.contMDiff (lift g p).1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (lift g p).2)
  have hc := (hd.comp p (hasMFDerivAt_lift hg.contMDiff p)).mfderiv
  show mfderiv (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ι id ∘ lift g) p ((0 : E), c) = _
  rw [hc]
  refine Prod.ext (map_zero (mfderiv I (𝓡∂ 2) ι (lift g p).1)) ?_
  rw [mfderiv_id]
  show (1 / (1 + p.2 ^ 2)) • c + slope (I := I) g p.1 (0 : E) = _
  simp

include hι in
/-- **The image of a simple arc is a simple arc.** -/
theorem isSimpleArc_pushWeb (hg : IsBandHeight I ι g) (h : W.IsSimpleArc A B s t) :
    ((hι.isPushMap hg).pushWeb W).IsSimpleArc (ι '' A) (ι '' B) s t := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hinj, hup⟩ := h
  set hΓ := hι.isPushMap hg
  have hc : (fun i => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g)
      ((Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) i)) = Fin.elim0 :=
    funext fun i => i.elim0
  refine ⟨IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g) γ, hc ▸ hΓ.isWebParam hp, ?_, ?_, ?_,
    ⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩, fun r hr r' hr' e => hinj hr hr' (hι.injective e),
    fun r hr => ?_⟩
  · rw [← hc, hΓ.webFrames_push hp, ← hf]
    rfl
  · rw [hΓ.webVertices_push, ← hv]
    rfl
  · rw [hΓ.webStates_push, ← hs]
    rfl
  · obtain ⟨c, hc0, hc'⟩ := hup r hr
    refine ⟨1 / (1 + (γ r).proj.2 ^ 2) * c, by positivity, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (bandMap ι g) (γ r).proj (γ r).2 = _
    rw [hc']
    exact hι.mfderiv_bandMap_vertical hg (γ r).proj c

include hι in
/-- The ends of the image in the lower and the higher band are in this order in height. -/
theorem snd_lt_of_mem_pushWeb (hg : IsBandHeight I ι g) (hA : A ⊆ I.boundary S)
    (hB : B ⊆ I.boundary S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, bandValue ((ι a).1 1) < bandValue ((ι b).1 1)) :
    ∀ z ∈ ((hι.isPushMap hg).pushWeb W).carrier, ∀ z' ∈ ((hι.isPushMap hg).pushWeb W).carrier,
      z.1 ∈ ι '' A → z'.1 ∈ ι '' B → z.2 < z'.2 := by
  rw [IsPushMap.pushWeb_carrier]
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ ⟨a, ha, hap⟩ ⟨b, hb, hbq⟩
  obtain rfl : a = p.1 := hι.injective hap
  obtain rfl : b = q.1 := hι.injective hbq
  show Real.arctan p.2 + g p.1 < Real.arctan q.2 + g q.1
  rw [hg.eq_bandValue _ (hA ha), hg.eq_bandValue _ (hB hb)]
  linarith [bandValue_add_pi_le (hAB _ ha _ hb), Real.arctan_lt_pi_div_two p.2,
    Real.neg_pi_div_two_lt_arctan q.2]

omit [FiniteDimensional ℝ E] in
include hι in
/-- The image of a set of boundary points lies on the boundary line. -/
theorem image_subset_boundary (hA : A ⊆ I.boundary S) :
    ι '' A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_boundary_iff _).2 ((hι.boundary_iff a).1 (hA ha))

end IsBandModel

end Skein.SLnTriangle
