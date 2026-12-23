/-
Positive orderings of one tetrahedron and of two adjacent tetrahedra.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.ChartSign
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Reordering
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.SmoothingSimplex
import Canon.SimplicialComplex.SingularManifold

/-!
# Positive orderings over a map which is an embedding on the interior

Let `π : M → X` map the interior of an oriented 3-manifold injectively onto a part of a
triangulated space.  Two parametrisations over one connected piece of that part induce the same
sign, so an odd reordering of a positive ordering of a tetrahedron is not positive, and two
positive orderings of adjacent tetrahedra do not differ in their first vertex alone.  If every
tetrahedron has a positive ordering, these orderings are an orientation of the complex.

## Main results

* `ShortProofs.TuraevViroExtended.det_pos_iff_of_parametrisations`
* `ShortProofs.TuraevViroExtended.sign_eq_one_of_isPositiveOrderingOver`
* `ShortProofs.TuraevViroExtended.not_isPositiveOrderingOver_of_adjacent`
* `ShortProofs.TuraevViroExtended.isOrientation_isPositiveOrderingOver`
-/

open Set Filter Module TopologicalSpace Topology TriangulationB AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An injective continuous map from an open subset of space to a 3-manifold is open. -/
theorem isOpen_image_of_injOn_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] (hn : finrank ℝ E = 3) {V : Set E3} (hV : IsOpen V)
    {g : E3 → M} (hg : ContinuousOn g V) (hinj : InjOn g V) : IsOpen (g '' V) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hn]; norm_num)
  have hN : ∀ p : V, ∃ φ : OpenPartialHomeomorph V E3, p ∈ φ.source := fun p => by
    have : Nonempty V := ⟨p⟩
    exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ hV.isOpenEmbedding_subtypeVal, by simp⟩
  have h := (Brouwer.isOpenMap_of_continuous_of_injective (ι := I)
    (show finrank ℝ E3 = finrank ℝ E by rw [hn, finrank_euclideanSpace_fin]) I.continuous
    I.injective hN (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hg.domRestrict
    hinj.injective).isOpen_range
  rwa [range_domRestrict] at h

/-- The open standard simplex is convex. -/
theorem convex_openSimplex_space (d : ℕ) : Convex ℝ (openSimplex d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show b = 1 by linarith] using hy.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [show b = 1 by linarith]
      linarith [hy.2]
    · nlinarith [hy.2, mul_pos ha' (sub_pos.2 hx.2), mul_nonneg hb (sub_nonneg.2 hy.2.le)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {X : Type*} [TopologicalSpace X] {π : M → X}

variable (hfib : ∀ p q : M, I.IsInteriorPoint p → π q = π p → q = p)
  (hemb : IsInducing fun p : I.interior M => π p)
include hfib hemb

/-- **Two parametrisations over one connected chart induce the same sign.** -/
theorem det_pos_iff_of_parametrisations (hn : finrank ℝ E = 3) {D : Set E3} (hDo : IsOpen D)
    (hDp : IsPreconnected D) {φ : E3 → X} (hφ : ContinuousOn φ D) (hinj : InjOn φ D)
    (hmem : ∀ u ∈ D, ∃ p, I.IsInteriorPoint p ∧ π p = φ u) {q q' : E3} (hq : q ∈ D)
    (hq' : q' ∈ D) {F F' : openSimplex 3 → M}
    (hF : ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F)
    (hF' : ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F')
    (σ σ' : E3 ≃L[ℝ] E3) (v v' : E3) (ht : σ q + v ∈ openSimplex 3)
    (ht' : σ' q' + v' ∈ openSimplex 3)
    (hφF : ∀ᶠ u in 𝓝 q, ∀ hu : σ u + v ∈ openSimplex 3, φ u = π (F ⟨σ u + v, hu⟩))
    (hφF' : ∀ᶠ u in 𝓝 q', ∀ hu : σ' u + v' ∈ openSimplex 3, φ u = π (F' ⟨σ' u + v', hu⟩)) :
    0 < LinearMap.det (σ.toLinearEquiv : E3 →ₗ[ℝ] E3) ↔
      0 < LinearMap.det (σ'.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hn]; norm_num)
  choose p hp using hmem
  let g : E3 → M := fun u => if hu : u ∈ D then p u hu else p q hq
  have hg : ∀ u ∈ D, I.IsInteriorPoint (g u) ∧ π (g u) = φ u := fun u hu => by
    simp only [g, dif_pos hu]
    exact hp u hu
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g₀ : D → I.interior M := fun u => ⟨g u, (hg u u.2).1⟩
    have hg₀ : Continuous g₀ := hemb.continuous_iff.2
      ((continuousOn_iff_continuous_domRestrict.1 hφ).congr fun u => (hg u u.2).2.symm)
    exact continuous_subtype_val.comp hg₀
  have hgi : InjOn g D := fun u hu w hw h =>
    hinj hu hw ((hg u hu).2.symm.trans ((congrArg π h).trans (hg w hw).2))
  have hopen : ∀ V ⊆ D, IsOpen V → IsOpen (g '' V) := fun V hV hVo =>
    isOpen_image_of_injOn_space I hn hVo (hgc.mono hV) (hgi.mono hV)
  have key : ∀ {F : openSimplex 3 → M},
      ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F →
      ∀ (σ : E3 ≃L[ℝ] E3) (v : E3) {q : E3}, q ∈ D → σ q + v ∈ openSimplex 3 →
      (∀ᶠ u in 𝓝 q, ∀ hu : σ u + v ∈ openSimplex 3, φ u = π (F ⟨σ u + v, hu⟩)) →
      Manifold.ChartRep o hgc q (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
        (if 0 < LinearMap.det (σ.toLinearEquiv : E3 →ₗ[ℝ] E3) then 1 else -1) := by
    intro F hF σ v q hq ht hφF
    refine chartRep_of_preserves hn hgc (hDo.mem_nhds hq) hgi (hg q hq).1 hF σ v ht ?_
    filter_upwards [hφF, hDo.mem_nhds hq] with u hu huD hut
    exact (hfib _ _ (hg u huD).1 ((hu hut).symm.trans (hg u huD).2.symm)).symm
  have h₁ := key hF σ v hq ht hφF
  have h₂ := key hF' σ' v' hq' ht' hφF'
  have h₁' := h₁.of_isPreconnected three_ne_zero hn finrank_euclideanSpace_fin hDo hgi hopen hDp
    subset_rfl hq hq'
  have h := h₁'.unique three_ne_zero hn finrank_euclideanSpace_fin hDo hgi hopen h₂
  by_cases a : 0 < LinearMap.det (σ.toLinearEquiv : E3 →ₗ[ℝ] E3) <;>
    by_cases b : 0 < LinearMap.det (σ'.toLinearEquiv : E3 →ₗ[ℝ] E3)
  · exact iff_of_true a b
  · rw [if_pos a, if_neg b] at h
    norm_num at h
  · rw [if_neg a, if_pos b] at h
    norm_num at h
  · exact iff_of_false a b

variable {T : TriangulationB X}

/-- **Reorderings of a positive ordering which are positive are even.** -/
theorem sign_eq_one_of_isPositiveOrderingOver (hn : finrank ℝ E = 3)
    {v : Fin 4 → Fin T.numVertices}
    (hmem : ∀ z : T.complex.stdRealization, (∀ j, 0 < (z : Fin T.numVertices → ℝ) (v j)) →
      ∃ p, I.IsInteriorPoint p ∧ π p = T.toHomeomorph z)
    (hv : T.IsPositiveOrderingOver o π v) (τ : Equiv.Perm (Fin 4))
    (hτ : T.IsPositiveOrderingOver o π (v ∘ τ)) : Equiv.Perm.sign τ = 1 := by
  classical
  obtain ⟨hi, hs, F, hF, hFp⟩ := hv
  obtain ⟨-, hs', F', hF', hF'p⟩ := hτ
  obtain ⟨σ, w, hdet, hσ⟩ := exists_affine_reordering τ.symm
  set c : E3 := WithLp.toLp 2 fun _ => 4⁻¹ with hcdef
  have hc : c ∈ openSimplex 3 := ⟨fun i => by simp [c], by simp [c]; norm_num⟩
  let φ : E3 → X := fun u => if hu : u ∈ openSimplex 3 then
    T.toHomeomorph (simplexPoint T.complex hs ⟨u, hu⟩) else π (F ⟨c, hc⟩)
  have hφu : ∀ u : openSimplex 3, φ u = T.toHomeomorph (simplexPoint T.complex hs u) :=
    fun u => dif_pos u.2
  have hinj : InjOn φ (openSimplex 3 : Set E3) := fun u hu u' hu' h => by
    rw [hφu ⟨u, hu⟩, hφu ⟨u', hu'⟩] at h
    have h' := congrArg (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ))
      (T.toHomeomorph.injective h)
    rw [coe_simplexPoint, coe_simplexPoint] at h'
    simpa [coordinates_affinePoint hi] using congrArg (coordinates v) h'
  have hcont : ContinuousOn φ (openSimplex 3 : Set E3) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (T.toHomeomorph.continuous.comp
      (((continuous_affinePoint v).comp continuous_subtype_val).subtype_mk _)).congr
      fun u => (hφu u).symm
  have hiff := det_pos_iff_of_parametrisations hfib hemb hn (openSimplex 3).isOpen
    (Convex.isPreconnected (convex_openSimplex_space 3)) hcont hinj (fun u hu =>
      (hmem _ (simplexPoint_mem_openCell T.complex hi hs ⟨u, hu⟩)).imp fun p hp =>
        ⟨hp.1, hp.2.trans (hφu ⟨u, hu⟩).symm⟩) hc hc hFp hF'p
    (ContinuousLinearEquiv.refl ℝ E3) σ 0 w (by simpa using hc) (hσ ⟨c, hc⟩).1
    (Eventually.of_forall fun u hu => by
      have hu' : u ∈ openSimplex 3 := by simpa using hu
      rw [hF]
      refine (hφu ⟨u, hu'⟩).trans (congrArg (fun t => T.toHomeomorph (simplexPoint T.complex hs t))
        (Subtype.ext (by simp)))) ?_
  · have h0 : (0 : ℝ) < LinearMap.det (σ.toLinearEquiv : E3 →ₗ[ℝ] E3) := hiff.1 (by
      show (0 : ℝ) < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
      simp)
    rw [hdet, Equiv.Perm.sign_symm] at h0
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · exact h
    · rw [h] at h0
      norm_num at h0
  · filter_upwards [(openSimplex 3).isOpen.mem_nhds hc] with u hu hσu
    rw [hF']
    refine (hφu ⟨u, hu⟩).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
    show (stdSimplex.map v (barycentric ⟨u, hu⟩) : Fin T.numVertices → ℝ) =
      (stdSimplex.map (v ∘ τ) (barycentric ⟨σ u + w, hσu⟩) : Fin T.numVertices → ℝ)
    rw [(hσ ⟨u, hu⟩).2, stdSimplex.map_comp_apply, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]

omit hfib hemb in
/-- The reflection of space in the plane of the points of weight sum one, along the diagonal. -/
theorem exists_planeReflection : ∃ L : E3 ≃L[ℝ] E3,
    (∀ u i, L u i = u i - 2 / 3 * ∑ k, u k) ∧
      LinearMap.det (L.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  let A : E3 →ₗ[ℝ] E3 :=
    { toFun := fun u => WithLp.toLp 2 fun i => u i - 2 / 3 * ∑ k, u k
      map_add' := fun u u' => PiLp.ext fun i => by
        simp only [PiLp.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => PiLp.ext fun i => by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
        ring }
  have hinv : Function.Involutive A := fun u => PiLp.ext fun i => by
    show (u i - 2 / 3 * ∑ k, u k) - 2 / 3 * ∑ k, (u k - 2 / 3 * ∑ l, u l) = u i
    simp [Finset.sum_sub_distrib]
    ring
  refine ⟨(LinearEquiv.ofInvolutive A hinv).toContinuousLinearEquiv, fun u i => rfl, ?_⟩
  show LinearMap.det A = -1
  rw [← Manifold.Orientation.basisFun_det_apply_single, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, A, PiLp.single_apply, Fin.sum_univ_three]
  norm_num

/-- **Positive orderings of adjacent tetrahedra do not differ in their first vertex alone.** -/
theorem not_isPositiveOrderingOver_of_adjacent (hn : finrank ℝ E = 3)
    {v w : Fin 4 → Fin T.numVertices}
    (hmem : ∀ z : T.complex.stdRealization,
      (∀ i : Fin 3, 0 < (z : Fin T.numVertices → ℝ) (v i.succ)) →
        ∃ p, I.IsInteriorPoint p ∧ π p = T.toHomeomorph z)
    (h0 : v 0 ≠ w 0) (hsucc : ∀ i : Fin 3, v i.succ = w i.succ)
    (hv : T.IsPositiveOrderingOver o π v) : ¬ T.IsPositiveOrderingOver o π w := by
  classical
  intro hw
  obtain ⟨hvi, hvs, F, hF, hFp⟩ := hv
  obtain ⟨hwi, hws, F', hF', hF'p⟩ := hw
  obtain ⟨L, hL, hdet⟩ := exists_planeReflection
  set b : E3 := WithLp.toLp 2 fun _ => 2 / 3
  -- the part of space over the two tetrahedra
  let D : Set E3 := {u | (∀ i, 0 < u i) ∧ ∀ i, 0 < (L u + b) i}
  have hDo : IsOpen D := by
    have h : D = (⋂ i, {u | 0 < u i}) ∩ ⋂ i, {u | 0 < (L u + b) i} := by ext; simp [D]
    rw [h]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ i)).inter (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp
          (L.continuous.add continuous_const)))
  have hDc : Convex ℝ D := fun x hx y hy a c ha hc hac => by
    have hb : ∀ i, b i = a * b i + c * b i := fun i => by rw [← add_mul, hac, one_mul]
    constructor <;> intro i <;>
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · rcases ha.eq_or_lt with rfl | ha'
      · simpa [show c = 1 by linarith] using hy.1 i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 i)) (mul_nonneg hc (hy.1 i).le)
    · have h1 : 0 < L x i + b i := hx.2 i
      have h2 : 0 < L y i + b i := hy.2 i
      rcases ha.eq_or_lt with rfl | ha'
      · rw [show c = 1 by linarith]
        linarith
      · nlinarith [mul_pos ha' h1, mul_nonneg hc h2.le, hb i]
  have hsumL : ∀ u, ∑ i, (L u + b) i = 2 - ∑ i, u i := fun u => by
    simp [hL, b, Fin.sum_univ_three]
    ring
  let point : E3 → Fin T.numVertices → ℝ := fun u =>
    if ∑ i, u i ≤ 1 then affinePoint v u else affinePoint w (L u + b)
  have hneg : ∀ {u : E3}, ¬ ∑ i, u i ≤ 1 → ∑ i, (L u + b) i ≤ 1 := fun {u} h => by
    rw [hsumL]
    linarith [not_le.1 h]
  have hcons : ∀ {u : E3}, (∀ i, 0 < u i) → ∑ i, u i ≤ 1 →
      ∀ j, 0 ≤ (Fin.cons (1 - ∑ i, u i) fun i => u i : Fin 4 → ℝ) j := fun hu hs =>
    Fin.cases (by simpa using hs) fun i => by simpa using (hu i).le
  have hreal : ∀ {s : Fin 4 → Fin T.numVertices}, Finset.univ.image s ∈ T.faces → ∀ {u : E3},
      (∀ i, 0 < u i) → ∑ i, u i ≤ 1 → affinePoint s u ∈ T.complex.stdRealization :=
    fun {s} hs {u} hu hsum => T.complex.map_mem_realization s hs
      (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j))
      ⟨_, hcons hu hsum, by simp [Fin.sum_univ_succ]⟩
  have hpmem : ∀ u ∈ D, point u ∈ T.complex.stdRealization := fun u hu => by
    simp only [point]
    split_ifs with h
    · exact hreal hvs hu.1 h
    · exact hreal hws hu.2 (hneg h)
  have hpos : ∀ u ∈ D, ∀ i : Fin 3, 0 < point u (v i.succ) := fun u hu i => by
    simp only [point]
    split_ifs with h
    · rw [affinePoint_apply hvi]
      simpa using hu.1 i
    · rw [hsucc, affinePoint_apply hwi]
      simpa using hu.2 i
  have hagree : ∀ u : E3, ∑ i, u i = 1 → affinePoint v u = affinePoint w (L u + b) := fun u h1 => by
    have hLu : L u + b = u := PiLp.ext fun i => by simp [hL, h1, b]
    rw [hLu, affinePoint, affinePoint]
    funext m
    simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ (n := 3),
      Fin.cons_zero, Fin.cons_succ, sub_eq_zero.2 h1.symm, ite_self, zero_add, hsucc]
  have hpc : Continuous point :=
    Continuous.if_le (continuous_affinePoint v)
      ((continuous_affinePoint w).comp (L.continuous.add continuous_const))
      (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const hagree
  have hv0 : ∀ j, v 0 ≠ w j := Fin.cases h0 fun i h => by
    rw [← hsucc] at h
    exact Fin.succ_ne_zero i (hvi h).symm
  have hw0 : ∀ j, w 0 ≠ v j := Fin.cases h0.symm fun i h => by
    rw [hsucc] at h
    exact Fin.succ_ne_zero i (hwi h).symm
  have hzero : ∀ {s : Fin 4 → Fin T.numVertices} {x : Fin T.numVertices} (u : E3),
      (∀ j, x ≠ s j) → affinePoint s u x = 0 := fun {s x} u hx => by
    rw [affinePoint, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2.symm (hx j)
  -- the signed weight off the common triangle
  have hheight : ∀ u, point u (v 0) - point u (w 0) = 1 - ∑ i, u i := fun u => by
    simp only [point]
    split_ifs with h
    · rw [hzero u hw0, affinePoint_apply hvi, Fin.cons_zero, sub_zero]
    · rw [hzero _ hv0, affinePoint_apply hwi, Fin.cons_zero, hsumL]
      ring
  have hpinj : InjOn point D := fun u _ u' _ h => by
    have hs : ∑ i, u i = ∑ i, u' i := by
      linarith [hheight u, hheight u', congrFun h (v 0), congrFun h (w 0)]
    simp only [point, hs] at h
    split_ifs at h
    · simpa [coordinates_affinePoint hvi] using congrArg (coordinates v) h
    · have h' : L u + b = L u' + b := by
        simpa [coordinates_affinePoint hwi] using congrArg (coordinates w) h
      exact L.injective (add_right_cancel h')
  let φ : E3 → X := fun u => if hu : u ∈ D then T.toHomeomorph ⟨point u, hpmem u hu⟩ else
    T.toHomeomorph (simplexPoint T.complex hvs ⟨WithLp.toLp 2 fun _ => 4⁻¹,
      fun i => by simp, by simp; norm_num⟩)
  have hφD : ∀ u (hu : u ∈ D), φ u = T.toHomeomorph ⟨point u, hpmem u hu⟩ :=
    fun u hu => dif_pos hu
  have hφc : ContinuousOn φ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (T.toHomeomorph.continuous.comp ((hpc.comp continuous_subtype_val).subtype_mk
      fun u : D => hpmem u u.2)).congr fun u => (hφD u u.2).symm
  have hφi : InjOn φ D := fun u hu u' hu' h => by
    simp only [φ, dif_pos hu, dif_pos hu'] at h
    exact hpinj hu hu' (congrArg Subtype.val (T.toHomeomorph.injective h))
  set q : E3 := WithLp.toLp 2 fun _ => 4⁻¹
  set q' : E3 := WithLp.toLp 2 fun _ => 2 / 5
  have hq : q ∈ D := ⟨fun i => by simp [q], fun i => by simp [hL, q, b]; norm_num⟩
  have hq' : q' ∈ D := ⟨fun i => by simp [q'], fun i => by simp [hL, q', b]; norm_num⟩
  have hqs : q ∈ openSimplex 3 := ⟨fun i => by simp [q], by simp [q]; norm_num⟩
  have hq's : L q' + b ∈ openSimplex 3 := ⟨hq'.2, by rw [hsumL]; simp [q']; norm_num⟩
  have hiff := det_pos_iff_of_parametrisations hfib hemb hn hDo hDc.isPreconnected hφc hφi
    (fun u hu => (hmem ⟨_, hpmem u hu⟩ (hpos u hu)).imp fun p hp =>
      ⟨hp.1, hp.2.trans (hφD u hu).symm⟩) hq hq' hFp hF'p
    (ContinuousLinearEquiv.refl ℝ E3) L 0 b (by simpa using hqs) hq's ?_ ?_
  · have h := hiff.1 (by
      show (0 : ℝ) < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
      simp)
    rw [hdet] at h
    norm_num at h
  · filter_upwards [hDo.mem_nhds hq, (openSimplex 3).isOpen.mem_nhds hqs] with u hu hus hu'
    rw [hF]
    simp only [φ, dif_pos hu]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    show point u = affinePoint v ((ContinuousLinearEquiv.refl ℝ E3) u + 0)
    simp only [point, if_pos hus.2.le, ContinuousLinearEquiv.refl_apply, add_zero]
  · filter_upwards [hDo.mem_nhds hq'] with u hu hu'
    rw [hF']
    simp only [φ, dif_pos hu]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    show point u = affinePoint w (L u + b)
    have hgt : ¬ ∑ i, u i ≤ 1 := by
      have := hu'.2
      rw [hsumL] at this
      linarith
    simp only [point, if_neg hgt]

/-- **Positive orderings orient the complex.**  If every tetrahedron has a positive ordering and
the open stars of the triangles of two tetrahedra, as well as the open tetrahedra, lie over the
interior, the positive orderings are an orientation. -/
theorem isOrientation_isPositiveOrderingOver (hn : finrank ℝ E = 3)
    (hT : T.IsSmoothlyOrientable o π 3)
    (h4 : ∀ v : Fin 4 → Fin T.numVertices, Function.Injective v →
      Finset.univ.image v ∈ T.faces → ∀ z : T.complex.stdRealization,
        (∀ j, 0 < (z : Fin T.numVertices → ℝ) (v j)) →
          ∃ p, I.IsInteriorPoint p ∧ π p = T.toHomeomorph z)
    (h3 : ∀ v w : Fin 4 → Fin T.numVertices, Function.Injective v →
      Finset.univ.image v ∈ T.faces → Function.Injective w → Finset.univ.image w ∈ T.faces →
      v 0 ≠ w 0 → (∀ i : Fin 3, v i.succ = w i.succ) → ∀ z : T.complex.stdRealization,
        (∀ i : Fin 3, 0 < (z : Fin T.numVertices → ℝ) (v i.succ)) →
          ∃ p, I.IsInteriorPoint p ∧ π p = T.toHomeomorph z) :
    T.complex.toPreAbstractSimplicialComplex.IsOrientation
      {s : Fin 4 → Fin T.numVertices | T.IsPositiveOrderingOver o π s} := by
  classical
  have hperm : ∀ v : Fin 4 → Fin T.numVertices, Function.Injective v →
      Finset.univ.image v ∈ T.faces → ∀ ρ : Equiv.Perm (Fin 4),
      T.IsPositiveOrderingOver o π (v ∘ ρ) ↔
        (T.IsPositiveOrderingOver o π v ↔ Equiv.Perm.sign ρ = 1) := by
    intro v hi hs ρ
    obtain ⟨u, hu, hup⟩ := (hT _ hs).2 (by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin])
    -- the given ordering is a reordering of the positive one
    obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin 4), v = u ∘ τ := by
      have h : ∀ i, ∃ j, u j = v i := fun i => by
        simpa [← hu] using Finset.mem_image_of_mem v (Finset.mem_univ i)
      choose τ hτ using h
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 fun i j e =>
        hi (by rw [← hτ i, ← hτ j, e])), funext fun i => (hτ i).symm⟩
    have hiff : ∀ μ : Equiv.Perm (Fin 4),
        T.IsPositiveOrderingOver o π (u ∘ μ) ↔ Equiv.Perm.sign μ = 1 := fun μ =>
      ⟨sign_eq_one_of_isPositiveOrderingOver hfib hemb hn (h4 u hup.1 hup.2.choose) hup μ,
        (hup.comp_perm μ).1⟩
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, hiff, hiff, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h2 | h2 <;> simp [h1, h2]
  refine ⟨fun v hv => ⟨hv.1, hv.2.choose⟩, hperm, fun v w hvi hvs hwi hws h0 hsucc => ?_,
    Set.toFinite _, fun s hs => (hT s hs).1⟩
  have hne : ∀ {v w : Fin 4 → Fin T.numVertices}, Function.Injective v →
      Finset.univ.image v ∈ T.faces → Function.Injective w → Finset.univ.image w ∈ T.faces →
      v 0 ≠ w 0 → (∀ i : Fin 3, v i.succ = w i.succ) →
      T.IsPositiveOrderingOver o π v → ¬ T.IsPositiveOrderingOver o π w :=
    fun {v w} a b c d h0 hsucc =>
      not_isPositiveOrderingOver_of_adjacent hfib hemb hn (h3 v w a b c d h0 hsucc) h0 hsucc
  refine ⟨fun hv => hne hvi hvs hwi hws h0 (fun i => hsucc _ i.succ_ne_zero) hv, fun hw => ?_⟩
  -- exchange two vertices of the common triangle
  let ρ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hρ : Equiv.Perm.sign ρ = -1 := Equiv.Perm.sign_swap (by decide)
  have hflip : ∀ {u : Fin 4 → Fin T.numVertices}, Function.Injective u →
      Finset.univ.image u ∈ T.faces →
      (T.IsPositiveOrderingOver o π (u ∘ ρ) ↔ ¬ T.IsPositiveOrderingOver o π u) :=
    fun {u} a b => by rw [hperm u a b ρ, hρ]; simp
  have hface : ∀ {u : Fin 4 → Fin T.numVertices}, Finset.univ.image u ∈ T.faces →
      Finset.univ.image (u ∘ ρ) ∈ T.faces := fun {u} h => by
    rwa [← Finset.image_image, Finset.image_univ_equiv]
  by_contra hv
  have hρ0 : ρ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  refine hne (hvi.comp ρ.injective) (hface hvs) (hwi.comp ρ.injective) (hface hws)
    (by rwa [Function.comp_apply, Function.comp_apply, hρ0]) (fun i => ?_)
    ((hflip hvi hvs).2 hv) ((hflip hwi hws).2 hw)
  exact hsucc _ fun h => Fin.succ_ne_zero i (ρ.injective (h.trans hρ0.symm))

end ShortProofs.TuraevViroExtended

end
