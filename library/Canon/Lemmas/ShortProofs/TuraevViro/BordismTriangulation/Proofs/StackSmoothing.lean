/-
A smooth structure on a triangulated surface times the line.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Fan
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.StackWeights
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Atlas

/-!
# A smooth structure on a triangulated surface times the line

The height and the linear fans at the vertices are vertex maps for the staircase weights.  They
give a smooth structure on the product with the line in which the surface at height zero is
smooth, with the height of the sign of the first coordinate near it, and in which each triangle is
immersed smoothly up to its edges.

## Main results

* `ShortProofs.TuraevViroExtended.exists_smoothStructure_stack`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The signs of the levels and of their real values agree. -/
theorem sign_intCast (k : ℤ) : SignType.sign (k : ℝ) = SignType.sign k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (Int.cast_lt_zero.2 h)]
  · simp
  · rw [sign_pos h, sign_pos (Int.cast_pos.2 h)]

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  (T : TriangulationB B)

/-- The vertex map of `(a, k)` at `(b, l)`. -/
def stackPos (θ : Fin T.numVertices → Fin T.numVertices → ℂ)
    (u w : Fin T.numVertices × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w.2 : ℝ) - u.2, (θ u.1 w.1).re, (θ u.1 w.1).im]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] in
/-- The map of a vertex is the height over it and the fan of the coordinates. -/
theorem linearMapAt_stackPos (θ : Fin T.numVertices → Fin T.numVertices → ℂ)
    {u : Fin T.numVertices × ℤ} {z : B × ℝ} (hz : z ∈ (stackWeights T).openStar {u}) :
    (stackWeights T).linearMapAt (stackPos T θ u) u z =
      !₂[z.2 - u.2, (∑ i, (stackCoord T z.1 i : ℂ) * θ u.1 i).re,
        (∑ i, (stackCoord T z.1 i : ℂ) * θ u.1 i).im] := by
  classical
  rw [Manifold3.Weights.linearMapAt_eq_carrier _ hz]
  obtain ⟨h₁, h₂, h₃⟩ := sum_stackWeight (Finset.Subset.refl (stackCarrier T z))
  have key : ∀ f : Fin T.numVertices → ℝ,
      ∑ w ∈ stackCarrier T z, stackWeight T w z * f w.1 = ∑ i, stackCoord T z.1 i * f i := by
    intro f
    simp only [← h₁, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => by simp
  ext i
  change (∑ w ∈ stackCarrier T z, stackWeight T w z • stackPos T θ u w) i = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [stackPos, mul_sub, Finset.sum_sub_distrib, h₂, ← Finset.sum_mul, h₃]
  · simpa [stackPos, Complex.re_sum] using key fun i => (θ u.1 i).re
  · simpa [stackPos, Complex.im_sum] using key fun i => (θ u.1 i).im

/-- Vertex maps for the staircase, sided by the sign of the level. -/
theorem exists_stackVertexMaps :
    ∃ P : Manifold3.VertexMaps (stackWeights T), P.IsSided fun u => SignType.sign u.2 := by
  classical
  choose θ hθ using exists_starMap T
  refine ⟨⟨stackPos T θ, fun u z hz w hw h => ?_⟩, fun s hs => ?_, fun s _ u _ hu w _ => ?_⟩
  · rw [linearMapAt_stackPos T θ hz, linearMapAt_stackPos T θ hw] at h
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1, v 2)) h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h0, h1, h2⟩ := h'
    have hpos : ∀ q ∈ (stackWeights T).openStar {u}, 0 < stackCoord T q.1 u.1 := fun q hq =>
      (bounds_of_stackWeight_ne_zero (Manifold3.Weights.mem_openStar_singleton.1 hq).ne').1
    refine Prod.ext (T.toHomeomorph.symm.injective (Subtype.ext ?_)) (by simpa using h0)
    exact hθ u.1 ⟨(T.toHomeomorph.symm z.1).2, hpos z hz⟩
      ⟨(T.toHomeomorph.symm w.1).2, hpos w hw⟩
      (Complex.ext (by simpa [stackCoord] using h1) (by simpa [stackCoord] using h2))
  · by_cases h : ∀ u ∈ s, 0 ≤ u.2
    · exact Or.inl fun u hu => sign_nonneg_iff.2 (h u hu)
    · push Not at h
      obtain ⟨u, hu, hu0⟩ := h
      refine Or.inr fun w hw => sign_nonpos_iff.2 ?_
      rcases lt_trichotomy u.2 w.2 with h | h | h
      · have := (hs.2 u hu w hw h).1
        omega
      all_goals omega
  · rw [sign_eq_zero_iff] at hu
    simp [stackPos, hu]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] in
/-- The height of a point of the product has the sign of its second coordinate. -/
theorem sign_height_stack (z : B × ℝ) :
    SignType.sign ((stackWeights T).height (fun u => SignType.sign u.2) z) =
      SignType.sign z.2 := by
  classical
  obtain ⟨-, h, -⟩ := sum_stackWeight (Finset.Subset.refl (stackCarrier T z))
  conv_rhs => rw [← h]
  refine (Manifold3.sign_sum_eq (fun u _ => stackWeight_nonneg) (fun u _ => ?_) ?_).symm
  · rw [sign_intCast]
    beta_reduce
    cases SignType.sign u.2 <;> simp
  · by_cases h : ∀ u ∈ stackCarrier T z, 0 ≤ u.2
    · refine Or.inl fun u hu => ?_
      have := sign_nonneg_iff.2 (h u hu)
      beta_reduce
      revert this
      cases SignType.sign u.2 <;> simp
    · push Not at h
      obtain ⟨u, hu, hu0⟩ := h
      refine Or.inr fun w hw => ?_
      have hw0 : w.2 ≤ 0 := by
        rcases lt_trichotomy u.2 w.2 with h | h | h
        · have := ((stackCarrier_mem (T := T) (z := z)).2 u hu w hw h).1
          omega
        all_goals omega
      have := sign_nonpos_iff.2 hw0
      beta_reduce
      revert this
      cases SignType.sign w.2 <;> simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] in
/-- At height zero the weights are the coordinates, at the level zero. -/
theorem stackWeight_zero (p : B) (u : Fin T.numVertices × ℤ) :
    stackWeight T u (p, 0) = if u.2 = 0 then stackCoord T p u.1 else 0 := by
  have hx := stackCoord_mem_stdSimplex T p
  have h : ∀ D : Finset (Fin T.numVertices), ∀ k : ℤ,
      stackClamp k ((∑ b ∈ D, stackCoord T p b) + 0) =
        if k = 0 then ∑ b ∈ D, stackCoord T p b else if k < 0 then 1 else 0 := fun D k => by
    have h0 := Finset.sum_nonneg fun b (_ : b ∈ D) => hx.1 b
    have h1 := sum_le_one hx D
    rw [add_zero]
    split_ifs with hk hk'
    · subst hk
      rw [stackClamp_eq_sub (by simpa using h0) (by simpa using h1)]
      simp
    · have : ((k + 1 : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
      push_cast at this
      exact stackClamp_eq_one (by linarith)
    · have : ((1 : ℤ) : ℝ) ≤ k := Int.cast_le.2 (by omega)
      push_cast at this
      exact stackClamp_eq_zero (by linarith)
  rw [stackWeight, h, h, sum_Iic_eq]
  split_ifs with hk <;> simp

/-- **A smooth structure on a triangulated surface times the line** in which the height has near
height zero the sign of the first coordinate and each simplex at height zero is immersed
smoothly. -/
theorem exists_smoothStructure_stack [T2Space B] :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (B × ℝ),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ (B × ℝ) _ cs ∧
      ∀ p : B, ∃ φ ∈ cs.atlas, (p, 0) ∈ φ.source ∧
        (∀ r ∈ φ.source, SignType.sign (φ r 0) = SignType.sign r.2) ∧
        ∀ s ∈ T.faces, ∀ y : T.complex.stdRealization,
          (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
          T.toHomeomorph y = p →
          ∃ H : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3),
            ContDiffAt ℝ ∞ H y ∧
            (∀ v, (∀ i ∉ s, v i = 0) → ∑ i, v i = 0 → fderiv ℝ H y v = 0 → v = 0) ∧
            ∀ᶠ y' : T.complex.stdRealization in 𝓝 y,
              (y' : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
                φ (T.toHomeomorph y', 0) = H y' := by
  classical
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    (Homeomorph.toOpenPartialHomeomorph (((Homeomorph.prodComm _ _).trans
      ((Homeomorph.funUnique (Fin 1) ℝ).symm.prodCongr
        (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ))).trans
      ((Fin.appendHomeomorph 1 2).trans
        (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm))).singletonChartedSpace (by simp)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (B × ℝ) :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin 3)) (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (B × ℝ)
  obtain ⟨P, hP⟩ := exists_stackVertexMaps T
  obtain ⟨cs, hcs, -, hchart⟩ := P.exists_smoothStructure fun u => SignType.sign u.2
  refine ⟨cs, hcs, fun p => ?_⟩
  obtain ⟨φ, hφ, hpφ, hreg, hsign⟩ := hchart (p, 0)
  have h0 : (stackWeights T).height (fun u => SignType.sign u.2) (p, 0) = 0 :=
    sign_eq_zero_iff.1 ((sign_height_stack T (p, 0)).trans sign_zero)
  refine ⟨φ, hφ, hpφ, fun r hr => (hsign hP h0 r hr).trans (sign_height_stack T r),
    fun s hs y hy hyp => ?_⟩
  have hmem : ∀ y' : T.complex.stdRealization,
      (y' : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
      stackCarrier T (T.toHomeomorph y', 0) ⊆ s.image fun a => (a, (0 : ℤ)) := by
    intro y' hy' u hu
    have h := mem_stackCarrier.1 hu
    rw [stackWeight_zero] at h
    split_ifs at h with hk
    · refine Finset.mem_image.2 ⟨u.1, by_contra fun hus => ?_, Prod.ext rfl hk.symm⟩
      rw [show stackCoord T (T.toHomeomorph y') = y' by simp [stackCoord], hy'.2 _ hus] at h
      exact lt_irrefl _ h
    · exact absurd h (lt_irrefl _)
  have hs' : s.image (fun a => (a, (0 : ℤ))) ∈ (stackWeights T).faces := by
    refine ⟨by rwa [Finset.image_image, show Prod.fst ∘ (fun a => (a, (0 : ℤ))) = id from rfl,
      Finset.image_id], fun u hu w hw hlt => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
    exact absurd hlt (lt_irrefl _)
  obtain ⟨t, ht, hst, htc⟩ := P.exists_tetrahedron hs'
  obtain ⟨G, hGev, hGinj, hGe⟩ := hreg t ht htc (hyp ▸ (hmem y hy).trans hst)
  let A : (Fin T.numVertices → ℝ) →L[ℝ] (t → ℝ) := ContinuousLinearMap.pi fun u =>
    if (u : Fin T.numVertices × ℤ).2 = 0 then
      ContinuousLinearMap.proj (u : Fin T.numVertices × ℤ).1 else 0
  have hA : ∀ y' : T.complex.stdRealization,
      (stackWeights T).wt t (T.toHomeomorph y', 0) = A y' := fun y' => funext fun u => by
    show stackWeight T u (T.toHomeomorph y', 0) = _
    rw [stackWeight_zero]
    simp only [A, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp [stackCoord]
  have hwt := hA y
  rw [hyp] at hwt
  rw [hwt] at hGev hGinj
  refine ⟨G ∘ A, hGev.self_of_nhds.comp _ A.contDiff.contDiffAt, fun v hv hv1 hd => ?_, ?_⟩
  · rw [fderiv_comp _ (hGev.self_of_nhds.differentiableAt (by simp)) A.differentiableAt,
      A.fderiv] at hd
    have hAv : ∀ u : t, A v u = if (u : Fin T.numVertices × ℤ).2 = 0 then
        v (u : Fin T.numVertices × ℤ).1 else 0 := fun u => by
      simp only [A, ContinuousLinearMap.pi_apply]
      split_ifs <;> simp
    have hsum : ∑ u, A v u = 0 := by
      simp only [hAv]
      rw [Finset.sum_coe_sort t fun u => if u.2 = 0 then v u.1 else 0,
        ← Finset.sum_subset hst fun u hu hus => ?_, Finset.sum_image fun a _ b _ h => congrArg
          Prod.fst h]
      · simp only [if_true]
        rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi, hv1]
      · split_ifs with hk
        · exact hv _ fun h => hus (Finset.mem_image.2 ⟨u.1, h, Prod.ext rfl hk.symm⟩)
        · rfl
    have hzero := hGinj (A v) hsum hd
    funext a
    by_cases ha : a ∈ s
    · have := congrFun hzero ⟨(a, 0), hst (Finset.mem_image.2 ⟨a, ha, rfl⟩)⟩
      simpa [hAv] using this
    · exact hv a ha
  · have htend : Tendsto (fun y' : T.complex.stdRealization => (T.toHomeomorph y', (0 : ℝ)))
        (𝓝[{y' | (y' : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s}] y)
        (𝓝[(stackWeights T).closedFace t] (p, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hyp ▸ ((T.toHomeomorph.continuous.prodMk
        continuous_const).tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y' hy' => (hmem y' hy').trans hst⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (htend.eventually hGe)] with y' hy' hy's
    rw [hy' hy's, hA]
    rfl

end ShortProofs.TuraevViroExtended
