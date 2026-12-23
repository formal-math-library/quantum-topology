/-
Changed triangles of a planar triangulation made regular and positive.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.DerivativeSign
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.SignTool
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.Reparametrisation

/-!
# Changed triangles of a planar triangulation

When some triangles of a triangulated surface in the plane are changed, they can be made regular
by a motion that rests on all other simplices.  An ordering of a changed triangle is then
positive as soon as, near one point, its parametrisation is that of a positive ordering of an old
triangle after an injective map of the plane which somewhere has a derivative of positive
determinant.

## Main results

* `exists_regular_part`: the motion.
* `exists_planar_chart`: a positive ordering read in the plane.
* `isPositiveOrdering_of_motion`: the positive ordering of a changed triangle.
* `isPositiveOrderingOver_congr`: a kept triangle keeps its positive orderings.
-/

open Set Filter Function AbstractSimplicialComplex TriangulationB Manifold
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X]

/-- **Some triangles made regular.**  The triangles of `A` become regular by a motion which keeps
every closed simplex and rests on the points that have a zero weight in each triangle of `A`. -/
theorem exists_regular_part {ι : X → ℂ} (hι : Continuous ι) (hιi : Injective ι)
    (T : TriangulationB X) (hcard : ∀ s ∈ T.faces, s.card ≤ 3)
    {A : Set (Finset (Fin T.numVertices))} (hA : ∀ s ∈ A, s.card = 3) :
    ∃ e : T.complex.stdRealization ≃ₜ T.complex.stdRealization,
      (∀ s ∈ T.faces, ∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s →
          (e y : Fin T.numVertices → ℝ) ∈ closedFace s) ∧
      (∀ y : T.complex.stdRealization,
        (∀ s ∈ A, ∃ u ∈ s, (y : Fin T.numVertices → ℝ) u = 0) → e y = y) ∧
      ∀ v : Fin 3 → Fin T.numVertices, Injective v → Finset.univ.image v ∈ T.faces →
        Finset.univ.image v ∈ A → ∃ G : E2 → ℂ,
          (∀ (t : openSimplex 2) (y : T.complex.stdRealization),
            (y : Fin T.numVertices → ℝ) = stdSimplex.map v (barycentric t) →
              G t = ι (T.toHomeomorph (e y))) ∧
          ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] ℂ, HasFDerivAt G L t ∧ Bijective L := by
  classical
  obtain ⟨e, hkeep, heq, hreg⟩ := TuraevViro.Surfaces.exists_regular_reparametrisation hι hιi T
    hcard (g := id) (fun _ _ _ => continuousOn_id) fun _ _ _ => bijOn_id _
  let inside : T.complex.stdRealization → Prop := fun y =>
    ∃ s ∈ A, ∀ u ∈ s, (y : Fin T.numVertices → ℝ) u ≠ 0
  have hface : ∀ y : T.complex.stdRealization, ∃ f ∈ T.faces,
      (y : Fin T.numVertices → ℝ) ∈ closedFace f := fun y => by
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 y.2
    exact ⟨f, hf, hyf⟩
  -- the only face of a point inside is its triangle
  have huniq : ∀ (y : T.complex.stdRealization) {s f}, s ∈ A →
      (∀ u ∈ s, (y : Fin T.numVertices → ℝ) u ≠ 0) → f ∈ T.faces →
      (y : Fin T.numVertices → ℝ) ∈ closedFace f → s = f := fun y s f hs hy hf hyf =>
    Finset.eq_of_subset_of_card_le (fun u hu => by_contra fun h => hy u hu (hyf.2 u h))
      (by rw [hA s hs]; exact hcard f hf)
  -- on a side the motion rests
  have hside : ∀ {y : T.complex.stdRealization} {f : Finset (Fin T.numVertices)} {u},
      f ∈ T.faces → (y : Fin T.numVertices → ℝ) ∈ closedFace f → u ∈ f →
      (y : Fin T.numVertices → ℝ) u = 0 → e y = y := by
    intro y f u hf hyf hu h0
    have hy : (y : Fin T.numVertices → ℝ) ∈ closedFace (f.erase u) := ⟨hyf.1, fun w hw => by
      by_cases hwu : w = u
      · rw [hwu, h0]
      · exact hyf.2 w fun h => hw (Finset.mem_erase.2 ⟨hwu, h⟩)⟩
    have hne : (f.erase u).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hy.1.2
      rw [Finset.sum_eq_zero fun w _ => hy.2 w (by simp [he])] at this
      exact zero_ne_one this
    refine Subtype.ext (heq _ (T.down_closed f hf _ (Finset.erase_subset _ _) hne) ?_ y hy)
    rw [Finset.card_erase_of_mem hu]
    have := hcard f hf
    omega
  have hin : ∀ y, inside (e y) ↔ inside y := by
    intro y
    obtain ⟨f, hf, hyf⟩ := hface y
    refine ⟨fun ⟨s, hs, hy⟩ => ?_, fun ⟨s, hs, hy⟩ => ?_⟩
    · refine ⟨s, hs, fun u hu h0 => ?_⟩
      obtain rfl := huniq _ hs hy hf (hkeep f hf y hyf)
      exact hy u hu (by rw [hside hf hyf hu h0]; exact h0)
    · obtain rfl := huniq _ hs hy hf hyf
      refine ⟨s, hs, fun u hu h0 => hy u hu ?_⟩
      rwa [e.injective (hside hf (hkeep s hf y hyf) hu h0)] at h0
  let E : T.complex.stdRealization ≃ T.complex.stdRealization :=
    { toFun := fun y => if inside y then e y else y
      invFun := fun y => if inside y then e.symm y else y
      left_inv := fun y => by
        by_cases h : inside y
        · simp only [if_pos h, if_pos ((hin y).2 h), e.symm_apply_apply]
        · simp only [if_neg h]
      right_inv := fun y => by
        by_cases h : inside y
        · have h' : inside (e.symm y) := by rw [← hin, e.apply_symm_apply]; exact h
          simp only [if_pos h, if_pos h', e.apply_symm_apply]
        · simp only [if_neg h] }
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  have hc : Continuous E := by
    let F : {f // f ∈ T.faces} → Set T.complex.stdRealization := fun f =>
      Subtype.val ⁻¹' closedFace f.1
    have hcover : (⋃ f, F f) = univ := eq_univ_of_forall fun y => by
      obtain ⟨f, hf, hyf⟩ := hface y
      exact mem_iUnion.2 ⟨⟨f, hf⟩, hyf⟩
    rw [← continuousOn_univ, ← hcover]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun f => (isClosed_closedFace f.1).preimage continuous_subtype_val) fun f => ?_
    by_cases hfA : f.1 ∈ A
    · refine e.continuous.continuousOn.congr fun y hy => ?_
      show (if inside y then e y else y) = e y
      split_ifs with h
      · rfl
      obtain ⟨u, hu, h0⟩ : ∃ u ∈ f.1, (y : Fin T.numVertices → ℝ) u = 0 := by
        by_contra! hno
        exact h ⟨f.1, hfA, hno⟩
      exact (hside f.2 hy hu h0).symm
    · refine continuousOn_id.congr fun y hy => ?_
      exact if_neg fun ⟨s, hs, hys⟩ => hfA (huniq y hs hys f.2 hy ▸ hs)
  refine ⟨hc.homeoOfEquivCompactToT2 (f := E), fun s hs y hy => ?_, fun y hy => ?_,
    fun v hv hs hvA => ?_⟩
  · show ((if inside y then e y else y : T.complex.stdRealization) : Fin T.numVertices → ℝ) ∈ _
    split_ifs
    exacts [hkeep s hs y hy, hy]
  · exact if_neg fun ⟨s, hs, hys⟩ => let ⟨u, hu, h0⟩ := hy s hs; hys u hu h0
  · obtain ⟨G, hG, hGd⟩ := hreg v hv hs
    refine ⟨G, fun t y hy => (hG t y hy).trans ?_, hGd⟩
    have : inside y := ⟨_, hvA, fun u hu => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hy, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
        (fun l hl hne => absurd (hv (Finset.mem_filter.1 hl).2) hne) (by simp)]
      exact (ShortProofs.TVClosedValues.barycentric_pos t k).ne'⟩
    exact congrArg (fun z => ι (T.toHomeomorph z)) (if_pos this).symm

variable {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I 1 X]

/-- Triangulations by two complexes with one point on every place of a common simplex have the
same positive orderings of it. -/
theorem isPositiveOrderingOver_congr {n d : ℕ} {o : Manifold.Orientation I X} {π : X → Y}
    {K L : AbstractSimplicialComplex (Fin n)} {h : K.stdRealization ≃ₜ Y}
    {h' : L.stdRealization ≃ₜ Y} {v : Fin (d + 1) → Fin n} (hL : Finset.univ.image v ∈ L.faces)
    (heq : ∀ z (hz : z ∈ K.stdRealization) (hz' : z ∈ L.stdRealization),
      z ∈ closedFace (Finset.univ.image v) → h' ⟨z, hz'⟩ = h ⟨z, hz⟩)
    (hp : (TriangulationB.ofHomeomorph K h).IsPositiveOrderingOver o π v) :
    (TriangulationB.ofHomeomorph L h').IsPositiveOrderingOver o π v := by
  obtain ⟨hv, _, F, hF, hFp⟩ := hp
  exact ⟨hv, hL, F, fun t => (hF t).trans (heq _ _ _
    (map_mem_closedFace v (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) _)).symm, hFp⟩

section Planar

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {j : X → E2}

/-- **A positive ordering read in the plane.** -/
theorem exists_planar_chart (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j)
    (hpres : o.Preserves (Orientation.euclidean 2) j) {T : TriangulationB X}
    {v : Fin 3 → Fin T.numVertices} (h : T.IsPositiveOrdering o v) :
    ∃ G : E2 → E2,
      (∀ (t : openSimplex 2) (y : T.complex.stdRealization),
        (y : Fin T.numVertices → ℝ) = stdSimplex.map v (barycentric t) →
          G t = j (T.toHomeomorph y)) ∧
      ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] E2, HasFDerivAt G L t ∧
        0 < LinearMap.det L.toLinearMap := by
  classical
  obtain ⟨-, _, F, hF, hFp⟩ := h
  let G : E2 → E2 := fun t => if ht : t ∈ openSimplex 2 then j (F ⟨t, ht⟩) else 0
  have hG : ∀ t : openSimplex 2, G t.1 = j (F t) := fun t => dif_pos t.2
  refine ⟨G, fun t y hy => ?_, fun t₀ ht₀ => ?_⟩
  · rw [hG]
    exact congrArg j ((hF t).trans (congrArg T.toHomeomorph (Subtype.ext hy.symm)))
  set t : openSimplex 2 := ⟨t₀, ht₀⟩
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : openSimplex 2 → _) t :=
    (contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero
  have hjd := (hj (F t)).mdifferentiableAt one_ne_zero
  have hFd := mdifferentiableAt_of_preservesAt (hFp t)
  have hGd : MDifferentiableAt (𝓡 2) (𝓡 2) G t₀ := by
    let ρ : E2 → openSimplex 2 := fun u => if hu : u ∈ openSimplex 2 then ⟨u, hu⟩ else t
    have hρd : MDifferentiableAt (𝓡 2) (𝓡 2) ρ t₀ := by
      have hc : ContMDiffAt (𝓡 2) (𝓡 2) 1 (fun x : openSimplex 2 => ρ x) t :=
        contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun x => dif_pos x.2)
      exact (contMDiffAt_subtype_iff.1 hc).mdifferentiableAt one_ne_zero
    have hρt : ρ t₀ = t := dif_pos ht₀
    refine (MDifferentiableAt.comp t₀ (g := j ∘ F) (hρt.symm ▸ hjd.comp t hFd) hρd
      ).congr_of_eventuallyEq ?_
    filter_upwards [(openSimplex 2).isOpen.mem_nhds ht₀] with u hu
    show _ = j (F (ρ u))
    rw [show ρ u = ⟨u, hu⟩ from dif_pos hu]
    exact hG ⟨u, hu⟩
  refine ⟨fderiv ℝ G t₀, (mdifferentiableAt_iff_differentiableAt.1 hGd).hasFDerivAt, ?_⟩
  have hval' := Orientation.restrictOpens_preserves (Orientation.euclidean 2) (openSimplex 2)
  have hp : ((Orientation.euclidean 2).restrictOpens (openSimplex 2)).PreservesAt
      (Orientation.euclidean 2) (G ∘ Subtype.val) t :=
    ((hpres (F t)).comp (hFp t) hjd hFd).congr_of_eventuallyEq (.of_forall fun x => (hG x).symm)
  have hdet := Orientation.euclidean_preservesAt_iff_det_pos.1
    (Orientation.PreservesAt.of_comp_right (hval' t) hp hGd hval)
  rwa [← Orientation.basisFun_det_apply_single]

/-- **The positive ordering of a changed triangle.**  The ordering `w` of a triangle of `U` is
regular in the plane, and near one point it parametrises as the positive ordering `v` of a
triangle of `T` does after the injective map `M`, which somewhere has a derivative of positive
determinant.  Then `w` is positive. -/
theorem isPositiveOrdering_of_motion (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j) (hji : Injective j)
    (hpres : o.Preserves (Orientation.euclidean 2) j) {T U : TriangulationB X}
    {v : Fin 3 → Fin T.numVertices} (hv : T.IsPositiveOrdering o v)
    {w : Fin 3 → Fin U.numVertices} (hw : Injective w) (hwU : Finset.univ.image w ∈ U.faces)
    {G : E2 → E2}
    (hG : ∀ (t : openSimplex 2) (y : U.complex.stdRealization),
      (y : Fin U.numVertices → ℝ) = stdSimplex.map w (barycentric t) →
        G t = j (U.toHomeomorph y))
    (hGd : ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] E2, HasFDerivAt G L t ∧
      LinearMap.det L.toLinearMap ≠ 0)
    {M : E2 → E2} (hMc : Continuous M) (hMi : Injective M) {z : E2} {B : E2 →L[ℝ] E2}
    (hMz : HasFDerivAt M B z) (hB : 0 < LinearMap.det B.toLinearMap) {q : E2}
    (hq : q ∈ openSimplex 2) (hMq : M q ∈ openSimplex 2)
    (hMT : ∀ (t : openSimplex 2) (hMt : M t.1 ∈ openSimplex 2) (y : U.complex.stdRealization)
      (y' : T.complex.stdRealization),
      (y : Fin U.numVertices → ℝ) = stdSimplex.map w (barycentric t) →
      (y' : Fin T.numVertices → ℝ) = stdSimplex.map v (barycentric ⟨M t.1, hMt⟩) →
      U.toHomeomorph y = T.toHomeomorph y') :
    U.IsPositiveOrdering o w := by
  classical
  obtain ⟨G₀, hG₀, hG₀d⟩ := exists_planar_chart hj hpres hv
  have hE : 2 ≤ Module.finrank ℝ E2 := by simp
  have hvT : Finset.univ.image v ∈ T.faces := hv.2.choose
  have hyU : ∀ t : openSimplex 2,
      (stdSimplex.map w (barycentric t) : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization :=
    fun t => U.complex.map_mem_realization w hwU
      (fun k => Finset.mem_image_of_mem w (Finset.mem_univ k)) _
  let F : openSimplex 2 → X := fun t => U.toHomeomorph ⟨_, hyU t⟩
  have hFc : Continuous F := U.toHomeomorph.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp ((stdSimplex.continuous_map w).comp (by
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi (Fin.cases (by simp; fun_prop) fun i => by simp; fun_prop)))) _)
  have hFi : Injective F := fun t t' he => by
    have h1 := congrArg Subtype.val (U.toHomeomorph.injective he)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h2 := congrFun h1 (w i.succ)
    have hfl : (Finset.univ.filter fun l => w l = w i.succ) = {i.succ} := by
      ext l; simp [hw.eq_iff]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h2
    rw [hfl, Finset.sum_singleton, Finset.sum_singleton] at h2
    exact h2
  have hGF : ∀ t : openSimplex 2, j (F t) = G t.1 := fun t => (hG t ⟨_, hyU t⟩ rfl).symm
  choose L hL hL0 using fun t : openSimplex 2 => hGd t.1 t.2
  -- the motion preserves the orientation everywhere
  have hM : IsOrientationPreservingAt M q :=
    LocalDegree.isOrientationPreservingAt_of_isPreconnected hE isOpen_univ hMc.continuousOn
      hMi.injOn isPreconnected_univ subset_rfl (mem_univ z) (mem_univ q)
      (isOrientationPreservingAt_of_hasFDerivAt hMz (.of_forall fun _ => hMc.continuousAt) hB)
  obtain ⟨L₀, hL₀, hL₀p⟩ := hG₀d _ hMq
  have hG₀c : ∀ᶠ y in 𝓝 (M q), ContinuousAt G₀ y := by
    filter_upwards [(openSimplex 2).isOpen.mem_nhds hMq] with y hy
    obtain ⟨L', hL', -⟩ := hG₀d y hy
    exact hL'.continuousAt
  have hcomp : IsOrientationPreservingAt G q := by
    refine ((isOrientationPreservingAt_of_hasFDerivAt hL₀ hG₀c hL₀p).comp hM).congr ?_
    filter_upwards [(openSimplex 2).isOpen.mem_nhds hq,
      hMc.continuousAt.preimage_mem_nhds ((openSimplex 2).isOpen.mem_nhds hMq)] with t ht hMt
    show G₀ (M t) = G t
    rw [hG₀ ⟨M t, hMt⟩ ⟨_, T.complex.map_mem_realization v hvT
        (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _⟩ rfl,
      ← hGF ⟨t, ht⟩]
    exact congrArg j (hMT ⟨t, ht⟩ hMt _ _ rfl rfl).symm
  have hpos : 0 < (L ⟨q, hq⟩).det := (hL0 ⟨q, hq⟩).lt_or_gt.resolve_left fun h =>
    not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg (hL ⟨q, hq⟩) h hcomp
  have hGc : ContinuousOn G (openSimplex 2) := fun t ht =>
    (hL ⟨t, ht⟩).continuousAt.continuousWithinAt
  have hGi : InjOn G (openSimplex 2) := fun s hs t ht he => by
    rw [← hGF ⟨s, hs⟩, ← hGF ⟨t, ht⟩] at he
    exact congrArg Subtype.val (hFi (hji he))
  refine ⟨hw, hwU, F, fun _ => rfl,
    (TuraevViro.Surfaces.preserves_iff_det_pos hj hpres hFc hFi hGF hL).2 fun t => ?_⟩
  exact (det_pos_iff_of_injOn hE (openSimplex 2).isOpen
    (convex_openSimplex_space 2).isPreconnected hGc hGi hq t.2 (hL ⟨q, hq⟩) (hL t)
    (hL0 _) (hL0 t)).1 hpos

end Planar

end ShortProofs.TuraevViroExtended
