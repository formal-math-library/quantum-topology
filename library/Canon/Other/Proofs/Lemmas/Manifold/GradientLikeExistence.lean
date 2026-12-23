import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.QuadraticCutOff
import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Existence of gradient-like vector fields

On a closed manifold a Morse function can be changed near each critical point so that a linear
image of a chart is a Morse chart, and a Morse function with Morse charts at its critical points
has a gradient-like field: the linear fields of these charts and, elsewhere, fields along which
the function increases are glued by a partition of unity.

## Main results

* `exists_isMorseFunction_forall_isMorseChart`: a Morse function with Morse charts.
* `exists_isGradientLike_mem_of_forall_isMorseChart`: gradient-like fields of such a function
  with values in given convex sets;
* `exists_isGradientLike_of_forall_isMorseChart`: the same without conditions on the values.
* `exists_isMorseFunction_isGradientLike`: every closed manifold has both.
-/

noncomputable section

open Set Filter Function Metric Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- A non-degenerate symmetric bilinear form on `ℝⁿ` is, in suitable linear coordinates, a
diagonal form with signs. -/
theorem exists_linearEquiv_morseForm
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hinj : Injective B) :
    ∃ (i : ℕ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      i ≤ n ∧ ∀ y, morseForm i (A y) = (1 / 2 : ℝ) * B y y := by
  classical
  set E := EuclideanSpace ℝ (Fin n)
  let β : LinearMap.BilinMap ℝ E ℝ :=
    LinearMap.mk₂ ℝ (fun u v => (1 / 2 : ℝ) * B u v) (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring)
  have hassoc : ∀ u v, QuadraticMap.associated (R := ℝ) β.toQuadraticMap u v = β u v :=
    fun u v => by
    have h := LinearMap.congr_fun₂
      (QuadraticMap.two_nsmul_associated (R := ℝ) ℝ β.toQuadraticMap) u v
    simp only [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      LinearMap.BilinMap.toQuadraticMap_apply, nsmul_eq_mul, Nat.cast_ofNat, map_add,
      LinearMap.add_apply] at h
    have : β v u = β u v := by simp [β, hB v u]
    linarith
  have hQ : (QuadraticMap.associated (R := ℝ) β.toQuadraticMap).SeparatingLeft := fun u hu =>
    hinj (by
      rw [map_zero]
      ext v
      have := (hassoc u v).symm.trans (hu v)
      simpa [β] using this)
  obtain ⟨w, hw, ⟨e⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared β.toQuadraticMap hQ
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let w' : Fin n → ℝ := fun l => w (Fin.cast hn.symm l)
  set i : ℕ := Fintype.card {l : Fin n // w' l = -1} with hi
  have hin : i ≤ n := (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  have hc : Fintype.card {l : Fin n // (l : ℕ) < i} = Fintype.card {l : Fin n // w' l = -1} := by
    rw [Fintype.card_fin_lt_of_le hin, hi]
  have hc' : Fintype.card {l : Fin n // ¬(l : ℕ) < i} =
      Fintype.card {l : Fin n // ¬w' l = -1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq hc) (Fintype.equivOfCardEq hc')
  have hσ : ∀ l, w' (σ l) = morseSign i l := fun l => by
    unfold morseSign
    split_ifs with h
    · have : σ l = Fintype.equivOfCardEq hc ⟨l, h⟩ := by
        have hs : (Equiv.sumCompl fun x : Fin n => (x : ℕ) < i).symm l = Sum.inl ⟨l, h⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        simp [σ, Equiv.subtypeCongr, hs]
      rw [this]
      exact (Fintype.equivOfCardEq hc ⟨l, h⟩).2
    · have : σ l = Fintype.equivOfCardEq hc' ⟨l, h⟩ := by
        have hs : (Equiv.sumCompl fun x : Fin n => (x : ℕ) < i).symm l = Sum.inr ⟨l, h⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        simp [σ, Equiv.subtypeCongr, hs]
      rw [this]
      exact (hw _).resolve_left (Fintype.equivOfCardEq hc' ⟨l, h⟩).2
  let τ : Fin (Module.finrank ℝ E) ≃ Fin n := (finCongr hn).trans σ.symm
  refine ⟨i, (e.toLinearEquiv.trans ((LinearEquiv.funCongrLeft ℝ ℝ τ.symm).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)).toContinuousLinearEquiv, hin, fun y => ?_⟩
  calc morseForm i _ = ∑ l, morseSign i l * (e y (τ.symm l) * e y (τ.symm l)) :=
        Finset.sum_congr rfl fun l _ => by simp [sq]
    _ = ∑ m, w m * (e y m * e y m) := by
        refine Fintype.sum_equiv τ.symm _ _ fun l => ?_
        rw [← hσ l]
        rfl
    _ = β.toQuadraticMap y := by
        rw [← e.map_app y, QuadraticMap.weightedSumSquares_apply]
        simp
    _ = (1 / 2 : ℝ) * B y y := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f f' : M → ℝ} {p q : M} {i : ℕ}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A chart followed by a homeomorphism which is smooth in both directions is a chart. -/
theorem transHomeomorph_mem_maximalAtlas_of_contDiff
    (h : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (hT : ContDiff ℝ ∞ T)
    (hT' : ContDiff ℝ ∞ T.symm) :
    φ.transHomeomorph T ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
  (φ.transHomeomorph T).mem_maximalAtlas_of_contMDiffOn
    (hT.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas h))
    ((contMDiffOn_symm_of_mem_maximalAtlas h).comp hT'.contMDiff.contMDiffOn fun _ hy => hy)

omit [IsManifold (𝓡 n) ∞ M] in
/-- A chart restricted to an open set is a chart. -/
theorem restr_mem_maximalAtlas' (h : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {s : Set M}
    (hs : IsOpen s) : φ.restr s ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
  restr_mem_maximalAtlas _ h hs

omit [IsManifold (𝓡 n) ∞ M] in
/-- A Morse chart restricted to an open set on which another function agrees with the first is a
Morse chart of that function. -/
theorem IsMorseChart.restr (h : IsMorseChart f p i φ) {s : Set M} (hs : IsOpen s) (hp : p ∈ s)
    (heq : ∀ x ∈ s, f' x = f x) : IsMorseChart f' p i (φ.restr s) := by
  refine ⟨restr_mem_maximalAtlas' h.1 hs, ?_, by simpa using h.2.2.1, fun x hx => ?_⟩
  · rw [φ.restr_source' s hs]
    exact ⟨h.2.1, hp⟩
  · rw [φ.restr_source' s hs] at hx
    simpa [heq x hx.2, heq p hp] using h.2.2.2 x hx.1

omit [IsManifold (𝓡 n) ∞ M] in
/-- Being critical depends only on the germ. -/
theorem isCriticalPoint_iff_of_eventuallyEq (h : f =ᶠ[𝓝 p] f') :
    IsCriticalPoint (𝓡 n) f p ↔ IsCriticalPoint (𝓡 n) f' p := by
  rw [IsCriticalPoint, IsCriticalPoint, h.mdifferentiableAt_iff]
  constructor <;> rintro ⟨hd, hz⟩ <;> refine ⟨hd, ?_⟩
  exacts [h.mfderiv_eq.symm.trans hz, h.mfderiv_eq.trans hz]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The second derivative depends only on the germ. -/
theorem chartHessian_congr_of_eventuallyEq (h : f' =ᶠ[𝓝 p] f) :
    chartHessian (𝓡 n) f' p = chartHessian (𝓡 n) f p := by
  have hev : f' ∘ (extChartAt (𝓡 n) p).symm =ᶠ[𝓝 (extChartAt (𝓡 n) p p)]
      f ∘ (extChartAt (𝓡 n) p).symm :=
    h.comp_tendsto <| by
      have := (continuousAt_extChartAt_symm (I := 𝓡 n) p).tendsto
      rwa [extChartAt_to_inv] at this
  rw [chartHessian, chartHessian, hev.fderiv.fderiv_eq]

omit [IsManifold (𝓡 n) ∞ M] in
/-- Non-degeneracy depends only on the germ. -/
theorem IsNondegenerateCriticalPoint.congr_of_eventuallyEq
    (hp : IsNondegenerateCriticalPoint (𝓡 n) f p) (h : f' =ᶠ[𝓝 p] f) :
    IsNondegenerateCriticalPoint (𝓡 n) f' p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  refine ⟨h₁, h₂.congr_of_eventuallyEq h, (isCriticalPoint_iff_of_eventuallyEq h).2 h₃,
    fun u hu => h₄ u fun v => ?_⟩
  rw [← hu v, chartHessian_congr_of_eventuallyEq h]

variable [T2Space M]

/-- In any neighbourhood of a critical point a Morse function can be changed, without creating or
removing critical points or changing the value there or the second derivatives at them, so that it
has a Morse chart there. -/
theorem exists_isMorseChart_modification (hf : IsMorseFunction (𝓡 n) f)
    (hp : IsCriticalPoint (𝓡 n) f p) {U₀ : Set M} (hU₀ : U₀ ∈ 𝓝 p) :
    ∃ f', IsMorseFunction (𝓡 n) f' ∧ EqOn f' f U₀ᶜ ∧
      (∀ q, IsCriticalPoint (𝓡 n) f q → chartHessian (𝓡 n) f' q = chartHessian (𝓡 n) f q) ∧
      (∀ x, IsCriticalPoint (𝓡 n) f' x ↔ IsCriticalPoint (𝓡 n) f x) ∧
      (∀ q, IsCriticalPoint (𝓡 n) f q → q ≠ p → f' =ᶠ[𝓝 q] f) ∧ f' p = f p ∧
      ∃ i φ, IsMorseChart (n := n) f' p i φ := by
  classical
  have hpn := hf.2 p hp
  have hf2 : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x := fun x =>
    hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨U, hUp', hU, hpU⟩ := eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1
    (hpn.eventually_not_isCriticalPoint hf.1)).and (eventually_mem_set.2 hU₀))
  have hUp := fun x hx => (hUp' x hx).1
  set T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.addRight (-chartAt (EuclideanSpace ℝ (Fin n)) p p) with hT
  set e := ((chartAt (EuclideanSpace ℝ (Fin n)) p).restr U).transHomeomorph T with hedef
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff
      (restr_mem_maximalAtlas' (IsManifold.chart_mem_maximalAtlas p) hU) T
      (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
  have hes : e.source = (chartAt (EuclideanSpace ℝ (Fin n)) p).source ∩ U := by
    simp [hedef, hU.interior_eq]
  have hpe : p ∈ e.source := hes ▸ ⟨mem_chart_source _ p, hpU⟩
  have he0 : e p = 0 := by simp [hedef, hT]
  have h0e : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := he0 ▸ e.map_source hpe
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (e.symm y) - f p with hgdef
  have hes0 : e.symm 0 = p := he0 ▸ e.left_inv hpe
  have hg : ContDiffOn ℝ ∞ g e.target :=
    (contMDiffOn_iff_contDiffOn.1
      (hf.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))).sub contDiffOn_const
  have hdg : fderiv ℝ g = fderiv ℝ (f ∘ e.symm) := funext fun y => fderiv_sub_const (f p)
  obtain ⟨hg1, hg2⟩ := (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hpe
    BoundarylessManifold.isInteriorPoint (hf2 p)).1 hpn
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
    id_eq, he0, ← hdg] at hg1 hg2
  have hinj : Injective (fderiv ℝ (fderiv ℝ g) 0) :=
    (injective_iff_map_eq_zero _).2 fun u hu => hg2 u fun v => by simp [hu]
  obtain ⟨r, hr, hrV, G, hG, hGout, hGin, hGd⟩ :=
    exists_quadratic_cutOff e.open_target h0e hg (by simp [hgdef, hes0]) hg1 hinj
  set K : Set M := e.symm '' closedBall 0 r with hKdef
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hrV)).isClosed
  have hKs : K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hrV hy)
  set f₁ : M → ℝ := fun x => if x ∈ e.source then f p + G (e x) else f x with hf₁
  have hoff : ∀ x ∉ K, f₁ x = f x := fun x hx => by
    simp only [hf₁]
    split_ifs with hxs
    · have : r ≤ ‖e x‖ := by
        by_contra h
        exact hx ⟨e x, by simpa using (not_le.1 h).le, e.left_inv hxs⟩
      simp [hGout _ this, hgdef, e.left_inv hxs]
    · rfl
  have hfar : ∀ x ∉ K, f₁ =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hoff
  have hon : ∀ x ∈ e.source, f₁ =ᶠ[𝓝 x] fun z => f p + G (e z) := fun x hx =>
    eventually_of_mem (e.open_source.mem_nhds hx) fun z hz => if_pos hz
  have hf₁s : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₁ := fun x => by
    by_cases hx : x ∈ e.source
    · exact ((contMDiffAt_const (c := f p)).add
        ((hG.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).contMDiffAt.comp x
          (contMDiffAt_of_mem_maximalAtlas he hx))).congr_of_eventuallyEq (hon x hx)
    · exact hf.1.contMDiffAt.congr_of_eventuallyEq (hfar x fun h => hx (hKs h))
  -- the Morse chart
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ g) 0 u v = fderiv ℝ (fderiv ℝ g) 0 v u := fun u v =>
    (hg.contDiffAt (e.open_target.mem_nhds h0e)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u v
  obtain ⟨i, A, -, hA⟩ := exists_linearEquiv_morseForm _ hsymm hinj
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hGin
  have hG0 : G 0 = 0 := by simp [hO 0 h0O]
  have hW : IsOpen (e.source ∩ e ⁻¹' O) := e.isOpen_inter_preimage hOo
  have hchart : IsMorseChart f₁ p i
      ((e.restr (e.source ∩ e ⁻¹' O)).transHomeomorph A.toHomeomorph) := by
    have hWs : ((e.restr (e.source ∩ e ⁻¹' O)).transHomeomorph A.toHomeomorph).source =
        e.source ∩ e ⁻¹' O := by
      rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.restr_source' _ _ hW,
        ← inter_assoc, inter_self]
    refine ⟨transHomeomorph_mem_maximalAtlas_of_contDiff (restr_mem_maximalAtlas' he hW) _
      A.contDiff A.symm.contDiff, ?_, by simp [he0], fun x hx => ?_⟩
    · rw [hWs]
      exact ⟨hpe, by rwa [mem_preimage, he0]⟩
    · rw [hWs] at hx
      have := hA (e x)
      simp only [morseForm] at this
      simp [hf₁, hx.1, hpe, he0, hG0, hO _ hx.2, this]
  have hf₁2 : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f₁ x := fun x =>
    hf₁s.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hnone : ∀ x ∈ K, x ≠ p → ¬ IsCriticalPoint (𝓡 n) f₁ x := fun x hx hxp hc => by
    have hxs := hKs hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy0 : y ≠ 0 := fun h => hxp (h ▸ hes0)
    rw [isCriticalPoint_iff_fderiv_extend_eq_zero he hxs BoundarylessManifold.isInteriorPoint
      (hf₁2 _)] at hc
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
      id_eq, e.right_inv (hrV hy)] at hc
    have hev : f₁ ∘ e.symm =ᶠ[𝓝 y] fun z => f p + G z :=
      eventually_of_mem (e.open_target.mem_nhds (hrV hy)) fun z hz => by
        simp [hf₁, e.map_target hz, e.right_inv hz]
    rw [hev.fderiv_eq, fderiv_const_add] at hc
    exact hGd y (by simpa using hy) hy0 hc
  have hiff : ∀ x, IsCriticalPoint (𝓡 n) f₁ x ↔ IsCriticalPoint (𝓡 n) f x := fun x => by
    by_cases hx : x ∈ K
    · by_cases hxp : x = p
      · subst hxp
        exact ⟨fun _ => hp, fun _ => (hchart.isNondegenerateCriticalPoint (hf₁2 x)).2.2.1⟩
      · have hxU : x ∈ U := ((hes ▸ hKs hx :) : _ ∧ _).2
        exact ⟨fun h => absurd h (hnone x hx hxp), fun h => absurd h (hUp x hxU hxp)⟩
    · exact isCriticalPoint_iff_of_eventuallyEq (hfar x hx)
  have hKU : K ⊆ U := fun x hx => ((hes ▸ hKs hx :) : _ ∧ _).2
  refine ⟨f₁, ⟨hf₁s, fun x hx => ?_⟩, fun x hx => hoff x fun hxK => hx (hUp' x (hKU hxK)).2,
    fun q hq => ?_, hiff, fun q hq hqp => hfar q fun hqK => ?_,
    by simp [hf₁, hpe, he0, hG0], i, _, hchart⟩
  · by_cases hxp : x = p
    · exact hxp ▸ hchart.isNondegenerateCriticalPoint (hf₁2 p)
    · exact (hf.2 x ((hiff x).1 hx)).congr_of_eventuallyEq
        (hfar x fun hxK => hnone x hxK hxp hx)
  · by_cases hqK : q ∈ K
    · obtain rfl : q = p := by
        by_contra hqp
        exact hUp q (hKU hqK) hqp hq
      -- both second derivatives are that of the cut-off remainder's quadratic part
      set c := chartAt (EuclideanSpace ℝ (Fin n)) q
      have hext : extChartAt (𝓡 n) q q = c q := by simp [c]
      have hback : ∀ᶠ y in 𝓝 (c q), y + -c q ∈ e.target ∧ c.symm y = e.symm (y + -c q) := by
        filter_upwards [((continuous_add_const (-c q)).tendsto' (c q) 0 (by simp)).eventually
          (e.open_target.eventually_mem h0e)] with y hy
        refine ⟨hy, ?_⟩
        simp [hedef, hT, c, Homeomorph.addRight]
      have h1 : f₁ ∘ (extChartAt (𝓡 n) q).symm =ᶠ[𝓝 (c q)]
          fun y => f q + G (y + -c q) := hback.mono fun y hy => by
        simp [hf₁, c, hy.2, e.map_target hy.1, e.right_inv hy.1]
      have h2 : f ∘ (extChartAt (𝓡 n) q).symm =ᶠ[𝓝 (c q)]
          fun y => f q + g (y + -c q) := hback.mono fun y hy => by
        simp [hgdef, c, hy.2]
      set B := fderiv ℝ (fderiv ℝ g) 0
      have hGB : fderiv ℝ (fderiv ℝ G) 0 = B := by
        have hGev : G =ᶠ[𝓝 0] fun y => (1 / 2 : ℝ) * B y y := hGin
        rw [hGev.fderiv.fderiv_eq,
          show fderiv ℝ (fun y => (1 / 2 : ℝ) * B y y) = ⇑B from
            funext fun y => (hasFDerivAt_half_bilinear B hsymm y).fderiv, B.fderiv]
      rw [chartHessian, chartHessian, hext, h1.fderiv.fderiv_eq, h2.fderiv.fderiv_eq]
      rw [show (fderiv ℝ fun y => f q + G (y + -c q)) = fun y => fderiv ℝ G (y + -c q) from
          funext fun y => by rw [fderiv_const_add, fderiv_comp_add_right],
        show (fderiv ℝ fun y => f q + g (y + -c q)) = fun y => fderiv ℝ g (y + -c q) from
          funext fun y => by rw [fderiv_const_add, fderiv_comp_add_right],
        fderiv_comp_add_right, fderiv_comp_add_right, add_neg_cancel, hGB]
    · exact chartHessian_congr_of_eventuallyEq (hfar q hqK)
  · exact hUp q (hKU hqK) hqp hq

/-- A Morse function with finitely many critical points can be changed off a closed set, keeping
its critical points, their values and the second derivatives at them, so that each of them outside
that set has a Morse chart. -/
theorem exists_isMorseFunction_forall_isMorseChart_of_finite
    (hf : IsMorseFunction (𝓡 n) f) (hfin : {x | IsCriticalPoint (𝓡 n) f x}.Finite)
    {C : Set M} (hC : IsClosed C) :
    ∃ f', IsMorseFunction (𝓡 n) f' ∧ EqOn f' f C ∧
      (∀ q, IsCriticalPoint (𝓡 n) f q → chartHessian (𝓡 n) f' q = chartHessian (𝓡 n) f q) ∧
      (∀ x, IsCriticalPoint (𝓡 n) f' x ↔ IsCriticalPoint (𝓡 n) f x) ∧
      (∀ q, IsCriticalPoint (𝓡 n) f q → f' q = f q) ∧
      ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ C → ∃ i φ, IsMorseChart (n := n) f' p i φ := by
  classical
  suffices ∀ s : Finset M, (∀ p ∈ s, IsCriticalPoint (𝓡 n) f p ∧ p ∉ C) →
      ∃ f', IsMorseFunction (𝓡 n) f' ∧ EqOn f' f C ∧
        (∀ q, IsCriticalPoint (𝓡 n) f q → chartHessian (𝓡 n) f' q = chartHessian (𝓡 n) f q) ∧
        (∀ x, IsCriticalPoint (𝓡 n) f' x ↔ IsCriticalPoint (𝓡 n) f x) ∧
        (∀ q, IsCriticalPoint (𝓡 n) f q → f' q = f q) ∧
        ∀ p ∈ s, ∃ i φ, IsMorseChart (n := n) f' p i φ by
    obtain ⟨f', h, hC', hH, h', hval, h''⟩ := this (hfin.toFinset.filter (· ∉ C)) (by simp)
    exact ⟨f', h, hC', hH, h', hval, fun p hp hpC => h'' p (by simp [hp, hpC])⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨f, hf, fun _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    fun _ _ => rfl, by simp⟩
  | insert a s ha ih =>
    intro hs
    obtain ⟨g, hg, hgC, hgH, hiff, hgval, hcharts⟩ := ih fun p hp =>
      hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨g', hg', hgC', hgH', hiff', hkeep, hval, hchart⟩ :=
      exists_isMorseChart_modification hg ((hiff a).2 (hs a (Finset.mem_insert_self a s)).1)
        (hC.isOpen_compl.mem_nhds (hs a (Finset.mem_insert_self a s)).2)
    refine ⟨g', hg', fun x hx => (hgC' (fun h => h hx)).trans (hgC hx),
      fun q hq => (hgH' q ((hiff q).2 hq)).trans (hgH q hq), fun x => (hiff' x).trans (hiff x),
      fun q hq => ?_, fun p hp => ?_⟩
    · by_cases hqa : q = a
      · rw [hqa, hval, hgval a (hs a (Finset.mem_insert_self a s)).1]
      · rw [(hkeep q ((hiff q).2 hq) hqa).eq_of_nhds, hgval q hq]
    obtain rfl | hps := Finset.mem_insert.1 hp
    · exact hchart
    obtain ⟨i, φ, hφ⟩ := hcharts p hps
    have hne : p ≠ a := fun h => ha (h ▸ hps)
    obtain ⟨W, hW, hWo, hpW⟩ :=
      eventually_nhds_iff.1 (hkeep p ((hiff p).2 (hs p hp).1) hne)
    exact ⟨i, _, hφ.restr hWo hpW hW⟩

/-- A Morse function on a closed manifold can be changed off a closed set, keeping its critical
points and the second derivatives at them, so that each of them outside that set has a Morse
chart. -/
theorem exists_isMorseFunction_forall_isMorseChart [CompactSpace M]
    (hf : IsMorseFunction (𝓡 n) f) {C : Set M} (hC : IsClosed C) :
    ∃ f', IsMorseFunction (𝓡 n) f' ∧ EqOn f' f C ∧
      (∀ q, IsCriticalPoint (𝓡 n) f q → chartHessian (𝓡 n) f' q = chartHessian (𝓡 n) f q) ∧
      (∀ x, IsCriticalPoint (𝓡 n) f' x ↔ IsCriticalPoint (𝓡 n) f x) ∧
      ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ C → ∃ i φ, IsMorseChart (n := n) f' p i φ :=
  let ⟨f', h, hC', hH, h', _, h''⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hf hf.finite_setOf_isCriticalPoint hC
  ⟨f', h, hC', hH, h', h''⟩

omit [T2Space M] in
/-- A smooth field in a chart comes from a smooth field on the domain of the chart, and the
derivative along it of a function is read in the chart. -/
theorem exists_chartField (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : ContDiff ℝ ∞ v) :
    ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) φ.source ∧
      ∀ x ∈ φ.source, differential (𝓡 n) (𝓡 n) φ x (V x) = v (φ x) ∧
        ∀ g : M → ℝ, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) g x →
          differential (𝓡 n) 𝓘(ℝ, ℝ) g x (V x) = fderiv ℝ (g ∘ φ.symm) (φ x) (v (φ x)) := by
  have hmd : φ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  refine ⟨fun x => mfderiv (𝓡 n) (𝓡 n) φ.symm (φ x) (v (φ x)), ?_, fun x hx => ⟨?_, fun g hg => ?_⟩⟩
  · have h1 : ContMDiffOn (𝓡 n).tangent (𝓡 n).tangent ∞
        (tangentMapWithin (𝓡 n) (𝓡 n) φ.symm φ.target)
        (TotalSpace.proj ⁻¹' φ.target) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffOn_tangentMapWithin (by simp)
        φ.open_target.uniqueMDiffOn
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y : EuclideanSpace ℝ (Fin n) =>
        (⟨y, v y⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)))) φ.target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 hv.contDiffOn
    refine ((h1.comp h2 fun y hy => hy).comp (contMDiffOn_of_mem_maximalAtlas hφ)
      fun x hx => φ.map_source hx).congr fun x hx => ?_
    simp only [comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_isOpen φ.open_target (φ.map_source hx), φ.left_inv hx]
  · have := congrArg (fun L => L (v (φ x))) (hmd.comp_symm_deriv (φ.map_source hx))
    rw [φ.left_inv hx] at this
    exact this
  · rw [← φ.left_inv hx] at hg
    have h := mfderiv_comp (φ x) hg
      ((contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hx)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, φ.left_inv hx] at h
    exact (congrArg (fun L => L (v (φ x))) h).symm

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Along the linear field of a Morse chart the function increases away from the centre. -/
theorem IsMorseChart.fderiv_comp_symm_pos (h : IsMorseChart f p i φ) {x : M} (hx : x ∈ φ.source)
    (hxp : x ≠ p) :
    0 < fderiv ℝ (f ∘ φ.symm) (φ x) (WithLp.toLp 2 fun l => morseSign i l * φ x l) := by
  obtain ⟨-, hp, h0, hf⟩ := h
  have hev : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun v => f p + morseForm i v :=
    eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hx)) fun v hv => by
      simpa [morseForm, φ.right_inv hv] using hf _ (φ.map_target hv)
  rw [hev.fderiv_eq, (hasFDerivAt_morseForm i (f p) (φ x)).fderiv]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  have hsq : ∀ l, 2 * morseSign i l * φ x l * (morseSign i l * φ x l) = 2 * φ x l ^ 2 := fun l => by
    linear_combination (2 * φ x l ^ 2) * morseSign_mul_self i l
  simp only [hsq]
  have hne : φ x ≠ 0 := fun h' => hxp (φ.injOn hx hp (h'.trans h0.symm))
  obtain ⟨l, hl⟩ : ∃ l, φ x l ≠ 0 := by
    by_contra! h'
    exact hne (PiLp.ext h')
  exact Finset.sum_pos' (fun m _ => by positivity) ⟨l, Finset.mem_univ l, by positivity⟩

omit [T2Space M] in
/-- Near a point of a chart where the function increases in a direction, the constant field of
the chart in that direction makes the function increase. -/
theorem exists_chartField_pos (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x₀ : M} (hx₀ : x₀ ∈ χ.source)
    {v₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < fderiv ℝ (f ∘ χ.symm) (χ x₀) v₀) :
    ∃ W ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
      ∀ y ∈ W, y ∈ χ.source ∧ differential (𝓡 n) (𝓡 n) χ y (V y) = v₀ ∧
        0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) := by
  obtain ⟨V, hV, hVd⟩ := exists_chartField hχ (v := fun _ => v₀) contDiff_const
  have hfχ : ContDiffOn ℝ ∞ (f ∘ χ.symm) χ.target := contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hf (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  have hcont : ContinuousAt (fun x => fderiv ℝ (f ∘ χ.symm) (χ x) v₀) x₀ :=
    (((hfχ.fderiv_of_isOpen χ.open_target (m := 0) (by simp)).continuousOn.continuousAt
      (χ.open_target.mem_nhds (χ.map_source hx₀))).comp (χ.continuousAt hx₀)).clm_apply
        continuousAt_const
  refine ⟨_, (χ.open_source.eventually_mem hx₀).and (hcont.eventually (lt_mem_nhds hpos)), V,
    hV.mono fun y hy => hy.1, fun y hy => ⟨hy.1, (hVd y hy.1).1, ?_⟩⟩
  rw [(hVd y hy.1).2 f (hf.mdifferentiableAt (by simp))]
  exact hy.2

omit [T2Space M] in
/-- Near a point which is not critical some smooth field makes the function increase. -/
theorem exists_local_field_pos (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x₀ : M}
    (hx : ¬IsCriticalPoint (𝓡 n) f x₀) :
    ∃ W ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
      ∀ y ∈ W, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x₀ w := by
    by_contra! h
    refine hx ⟨hf.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun w => ?_⟩
    have h1 := h w
    have h2 := h (-w)
    replace h2 := ((differential (𝓡 n) 𝓘(ℝ, ℝ) f x₀).map_neg w).symm.trans_le h2
    have h1' : differential (𝓡 n) 𝓘(ℝ, ℝ) f x₀ w = 0 :=
      le_antisymm h1 (neg_nonpos.1 h2)
    exact h1'
  set χ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ χ.source := mem_chart_source _ x₀
  set v₀ := differential (𝓡 n) (𝓡 n) χ x₀ w
  obtain ⟨V, -, hVd⟩ := exists_chartField hχ (v := fun _ => v₀) contDiff_const
  have hV₀ : V x₀ = w := by
    have hb : Injective (differential (𝓡 n) (𝓡 n) χ x₀) :=
      (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp)⟩ hx₀).1
    exact hb (hVd x₀ hx₀).1
  obtain ⟨W, hW, V', hV', hV'd⟩ := exists_chartField_pos hf hχ hx₀ (v₀ := v₀) (by
    rw [← (hVd x₀ hx₀).2 f (hf.mdifferentiableAt (by simp)), hV₀]
    exact hw)
  exact ⟨W, hW, V', hV', fun y hy => (hV'd y hy).2.2⟩

/-- A function on a σ-compact manifold with finitely many critical points, each with a Morse
chart, has a gradient-like field with values in given convex sets of tangent vectors, when the
linear fields of the charts and, near the other points, some fields increasing the function have
such values. -/
theorem exists_isGradientLike_mem_of_finite [SigmaCompactSpace M]
    (hf : IsMorseFunction (𝓡 n) f) (hC : {x | IsCriticalPoint (𝓡 n) f x}.Finite)
    (T : (x : M) → Set (TangentSpace (𝓡 n) x))
    (hT : ∀ x, Convex ℝ (T x))
    (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i φ, IsMorseChart (n := n) f p i φ ∧
      ∀ x ∈ φ.source, ∀ v, differential (𝓡 n) (𝓡 n) φ x v =
        WithLp.toLp 2 (fun l => morseSign i l * φ x l) → v ∈ T x)
    (hloc : ∀ x₀, ¬ IsCriticalPoint (𝓡 n) f x₀ → ∃ W ∈ 𝓝 x₀,
      ∃ V : (x : M) → TangentSpace (𝓡 n) x,
        ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
        ∀ y ∈ W, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) ∧ V y ∈ T y) :
    ∃ X, IsGradientLike (n := n) f X ∧ ∀ x, X x ∈ T x := by
  classical
  have hfd : ∀ x, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x := fun x =>
    hf.1.mdifferentiableAt (by simp)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set C := {x | IsCriticalPoint (𝓡 n) f x}
  have : Finite C := hC.to_subtype
  obtain ⟨U, hU, hdis⟩ := hC.t2_separation
  have hchart : ∀ q : C, ∃ i φ, IsMorseChart f (q : M) i φ ∧ φ.source ⊆ U q ∧
      ∀ x ∈ φ.source, ∀ v, differential (𝓡 n) (𝓡 n) φ x v =
        WithLp.toLp 2 (fun l => morseSign i l * φ x l) → v ∈ T x := fun q => by
    obtain ⟨i, φ, hφ, hφT⟩ := hc q q.2
    refine ⟨i, _, hφ.restr (hU q).2 (hU q).1 fun _ _ => rfl, ?_, fun x hx => ?_⟩
    · rw [φ.restr_source' _ (hU q).2]
      exact inter_subset_right
    · rw [φ.restr_source' _ (hU q).2] at hx
      exact hφT x hx.1
  choose idx φ hφ hφU hφT using hchart
  choose K hK hqK hKs using fun q : C => exists_compact_subset (φ q).open_source (hφ q).2.1
  have huniq : ∀ (q q' : C) (x : M), x ∈ (φ q).source → x ∈ (φ q').source → q' = q :=
    fun q q' x h h' => by
      by_contra hne
      exact (hdis q'.2 q.2 fun e => hne (Subtype.ext e)).le_bot ⟨hφU q' h', hφU q h⟩
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | v ∈ T x ∧ (¬ IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
      ∀ q : C, x ∈ K q → differential (𝓡 n) (𝓡 n) (φ q) x v =
        WithLp.toLp 2 fun l => morseSign (idx q) l * φ q x l}
  have key : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
      L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨hT x hu.1 hv.1 ha hb hab,
      fun hx => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.2.1 hx) (hv.2.1 hx) ha hb hab)
        (key _ a b u v).symm,
      fun q hq => (key _ a b u v).trans (by
        rw [hu.2.2 q hq, hv.2.2 q hq, ← add_smul, hab, one_smul])⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : ∃ q, x₀ ∈ K q
    · obtain ⟨q, hq⟩ := h₀
      obtain ⟨V, hV, hVd⟩ := exists_chartField (hφ q).1
        (v := fun y => WithLp.toLp 2 fun l => morseSign (idx q) l * y l) (by fun_prop)
      refine ⟨(φ q).source, (φ q).open_source.mem_nhds (hKs q hq), V, hV, fun y hy =>
        ⟨hφT q y hy _ (hVd y hy).1, fun hyc => ?_, fun q' hq' => ?_⟩⟩
      · rw [(hVd y hy).2 f (hfd y)]
        exact (hφ q).fderiv_comp_symm_pos hy fun e => hyc (e ▸ q.2)
      · obtain rfl := huniq q q' y hy (hKs q' hq')
        exact (hVd y hy).1
    · push Not at h₀
      have hc₀ : ¬ IsCriticalPoint (𝓡 n) f x₀ := fun h => h₀ ⟨x₀, h⟩ (interior_subset (hqK ⟨x₀, h⟩))
      obtain ⟨W, hW, V, hV, hVpos⟩ := hloc x₀ hc₀
      have hKc : ∀ᶠ x in 𝓝 x₀, ∀ q, x ∉ K q :=
        eventually_all.2 fun q => (hK q).isClosed.isOpen_compl.mem_nhds (h₀ q)
      exact ⟨_, Filter.inter_mem hW hKc, V, hV.mono inter_subset_left,
        fun y hy =>
          ⟨(hVpos y hy.1).2, fun _ => (hVpos y hy.1).1, fun q hq => absurd hq (hy.2 q)⟩⟩
  refine ⟨fun x => s x, ⟨s.contMDiff, fun x => (hs x).2.1, fun p hp => ?_⟩, fun x => (hs x).1⟩
  refine ⟨idx ⟨p, hp⟩, (φ ⟨p, hp⟩).restr (interior (K ⟨p, hp⟩)),
    (hφ ⟨p, hp⟩).restr isOpen_interior (hqK ⟨p, hp⟩) fun _ _ => rfl, fun x hx l => ?_⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior] at hx
  exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) ((hs x).2.2 _ (interior_subset hx.2))

/-- A function on a closed manifold with a Morse chart at each critical point has a gradient-like
field with values in given convex sets of tangent vectors, when the linear fields of the charts
and, near the other points, some fields increasing the function have such values. -/
theorem exists_isGradientLike_mem_of_forall_isMorseChart [CompactSpace M]
    (hf : IsMorseFunction (𝓡 n) f) (T : (x : M) → Set (TangentSpace (𝓡 n) x))
    (hT : ∀ x, Convex ℝ (T x))
    (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i φ, IsMorseChart (n := n) f p i φ ∧
      ∀ x ∈ φ.source, ∀ v, differential (𝓡 n) (𝓡 n) φ x v =
        WithLp.toLp 2 (fun l => morseSign i l * φ x l) → v ∈ T x)
    (hloc : ∀ x₀, ¬ IsCriticalPoint (𝓡 n) f x₀ → ∃ W ∈ 𝓝 x₀,
      ∃ V : (x : M) → TangentSpace (𝓡 n) x,
        ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
        ∀ y ∈ W, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) ∧ V y ∈ T y) :
    ∃ X, IsGradientLike (n := n) f X ∧ ∀ x, X x ∈ T x :=
  exists_isGradientLike_mem_of_finite hf hf.finite_setOf_isCriticalPoint T hT hc hloc

/-- A function on a closed manifold with a Morse chart at each critical point has a gradient-like
field. -/
theorem exists_isGradientLike_of_forall_isMorseChart [CompactSpace M]
    (hf : IsMorseFunction (𝓡 n) f)
    (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i φ, IsMorseChart (n := n) f p i φ) :
    ∃ X, IsGradientLike (n := n) f X := by
  obtain ⟨X, hX, -⟩ := exists_isGradientLike_mem_of_forall_isMorseChart hf (fun _ => univ)
    (fun _ => convex_univ)
    (fun p hp => let ⟨i, φ, h⟩ := hc p hp; ⟨i, φ, h, fun _ _ _ _ => trivial⟩)
    fun x hx => let ⟨W, hW, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx
      ⟨W, hW, V, hV, fun y hy => ⟨hpos y hy, trivial⟩⟩
  exact ⟨X, hX⟩

variable (n M) in
/-- Every closed manifold has a Morse function with a gradient-like field. -/
theorem exists_isMorseFunction_isGradientLike [CompactSpace M] :
    ∃ f X, IsMorseFunction (𝓡 n) f ∧ IsGradientLike (M := M) (n := n) f X := by
  have hbd : (𝓡 n).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨f₀, hf₀, -⟩ := exists_isMorseFunction_eq_near_boundary
    (I := 𝓡 n) (M := M) (g := fun _ => (1 / 2 : ℝ)) contMDiff_const
    (fun x hx => absurd hx (hbd ▸ notMem_empty x)) fun _ _ => by norm_num
  obtain ⟨f, hf, -, -, hiff, hcharts⟩ :=
    exists_isMorseFunction_forall_isMorseChart hf₀ isClosed_empty
  obtain ⟨X, hX⟩ := exists_isGradientLike_of_forall_isMorseChart hf
    fun p hp => hcharts p ((hiff p).1 hp) (notMem_empty p)
  exact ⟨f, X, hf, hX⟩

end Canon

end
