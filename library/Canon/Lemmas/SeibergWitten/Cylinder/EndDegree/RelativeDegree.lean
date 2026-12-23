/-
The difference of the degrees of two fields which agree outside a compact set does not see the
frame, and is local along open embeddings.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.FrameChange

/-!
# Relative degrees

The difference of the pull-backs of the area form by two maps to the sphere which agree outside a
compact set has compact support, horizontal or not.  A change of frame changes each map by a
rotation and a step between maps which are nowhere antipodal, and both terms cancel where the maps
agree.  So the difference of the degrees of two fields which agree outside a compact set can be
computed in any positive frame, in particular on an open piece with a frame of its own.

## Main results

* `SeibergWitten.Cylinder.integral_sum_mul_areaComponent_sub_eq_of_smul`: changes of frame.
* `SeibergWitten.Cylinder.degree_sub_eq_of_eqOn`: two frames on one manifold.
* `SeibergWitten.Cylinder.degree_sub_eq_of_isOpenEmbedding`: an open piece.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix MeasureTheory Module VectorField

noncomputable section

namespace SeibergWitten.Cylinder

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {f : Fin 3 → (x : N) → TangentSpace I' x}

/-- Coefficients in proportion by a positive factor give equal directions. -/
theorem direction_eq_of_coeff_eq_mul (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I' E' ∞ f univ) {v : (x : M) → TangentSpace I x}
    {u : (z : N) → TangentSpace I' z} {x : M} {z : N} {c : ℝ} (hc : 0 < c)
    (h : ∀ i, hf.coeff i z (u z) = c * he.coeff i x (v x)) :
    direction hf u z = direction he v x := by
  funext i
  simp only [direction, h, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, mul_inv]
  field_simp

end Pointwise

section Difference

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The pairing of a one-form with the difference of the pull-backs of the area form by two maps
which agree outside a compact set is integrable. -/
theorem integrable_sum_mul_areaComponent_sub
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) {n n' : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n') {K : Set M}
    (hK : IsCompact K) (heq : ∀ x ∉ K, n x = n' x) :
    Integrable (fun x => ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
      - areaComponent e n' (k + 1) (k + 2) x)) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine (continuous_finsetSum _ fun k _ => (hη k).continuous.mul
    ((contMDiff_areaComponent he hn _ _).continuous.sub
      (contMDiff_areaComponent he hn' _ _).continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun x hx => Finset.sum_eq_zero fun k _ => ?_)
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [(areaComponent_congr (e := e) (eventually_of_notMem_isCompact hK heq hx) _ _).self_of_nhds,
    sub_self, mul_zero]

/-- **A change of frame.**  Let `n` and `n'` be positive multiples of `∑ i, p i • a i` and
`∑ i, p' i • a i` for a positive triple `a`.  If `n = n'` and `p = p'` outside a compact set, the
difference of the pull-backs by `n` and `n'` pairs with a closed one-form as that by `p` and
`p'`. -/
theorem integral_sum_mul_areaComponent_sub_eq_of_smul
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hcl : ∀ k x, frameCurl he η k x = 0)
    {n n' p p' : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n') (hp : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ p)
    (hp' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ p') (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) (hp1 : ∀ x, p x ⬝ᵥ p x = 1) (hp'1 : ∀ x, p' x ⬝ᵥ p' x = 1)
    {a : Fin 3 → M → Fin 3 → ℝ} (ha : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a i))
    (hdet : ∀ x, 0 < a 0 x ⬝ᵥ (a 1 x ⨯₃ a 2 x))
    (hrel : ∀ x, ∃ c : ℝ, 0 < c ∧ n x = c • ∑ i, p x i • a i x)
    (hrel' : ∀ x, ∃ c : ℝ, 0 < c ∧ n' x = c • ∑ i, p' x i • a i x) {K : Set M} (hK : IsCompact K)
    (heq : ∀ x ∉ K, n x = n' x) (hpeq : ∀ x ∉ K, p x = p' x) :
    ∫ x, ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
        - areaComponent e n' (k + 1) (k + 2) x) ∂frameVolume e =
      ∫ x, ∑ k, η k x * (areaComponent e p (k + 1) (k + 2) x
        - areaComponent e p' (k + 1) (k + 2) x) ∂frameVolume e := by
  obtain ⟨q, hq, hqo, -, hqa, hpos, hq1⟩ := exists_contMDiff_orthonormal_triangular I ha hdet
  have hqdet : ∀ x, (Matrix.of fun i => q i x).det = 1 := by
    intro x
    rw [← hq1 x, triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  set rot : (M → Fin 3 → ℝ) → M → Fin 3 → ℝ := fun m y j => q j y ⬝ᵥ m y with hrot
  set τ : (M → Fin 3 → ℝ) → (M → Fin 3 → ℝ) → Fin 3 → M → ℝ := fun m r l y =>
    m y ⬝ᵥ angularVelocity e q l y + areaPrimitive e (rot m) r l y with hτ
  -- one pair: the difference is exact
  have hone : ∀ {m r : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ r → (∀ x, m x ⬝ᵥ m x = 1) → (∀ x, r x ⬝ᵥ r x = 1) →
      (∀ x, ∃ c : ℝ, 0 < c ∧ m x = c • ∑ i, r x i • a i x) →
      (∀ l, ContMDiff I 𝓘(ℝ) ∞ (τ m r l)) ∧ ∀ k x, areaComponent e m (k + 1) (k + 2) x
        - areaComponent e r (k + 1) (k + 2) x = frameCurl he (τ m r) k x := by
    intro m r hm hr hm1 hr1 hmr
    have hrm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (rot m) :=
      contMDiff_pi_space.2 fun j => contMDiff_dotProduct (hq j) hm
    have hrm1 : ∀ x, rot m x ⬝ᵥ rot m x = 1 := fun x => by
      rw [← hm1 x]
      exact dotProduct_coord_self_of_orthonormal (hqo x) (m x)
    have hne : ∀ x, 1 + rot m x ⬝ᵥ r x ≠ 0 := by
      intro x
      obtain ⟨c, hc, hx⟩ := hmr x
      exact one_add_dotProduct_coord_ne_zero_of_triangular (hqo x) (hqa x) (hpos x) (hr1 x) hc hx
        (hm1 x)
    have hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => m y ⬝ᵥ angularVelocity e q l y :=
      fun l => contMDiff_dotProduct hm (contMDiff_angularVelocity hE hq l)
    have hγ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (areaPrimitive e (rot m) r l) := fun l x =>
      contMDiffAt_areaPrimitive he hrm hr (hne x) l
    refine ⟨fun l => (hβ l).add (hγ l), fun k x => ?_⟩
    have hd : ∀ i l, frameDeriv e i (τ m r l) x =
        frameDeriv e i (fun y => m y ⬝ᵥ angularVelocity e q l y) x
          + frameDeriv e i (areaPrimitive e (rot m) r l) x := fun i l =>
      frameDeriv_fun_add e i ((hβ l x).mdifferentiableAt (by simp))
        ((hγ l x).mdifferentiableAt (by simp))
    have h1 := dotProduct_cross_frameDeriv_rows he hq hqo hqdet hm hm1 (k + 1) (k + 2) x
    have h2 := areaComponent_sub_of_contMDiff he hrm hr (Eventually.of_forall hrm1)
      (Eventually.of_forall hr1) (hne x) (k + 1) (k + 2)
    simp only [areaComponent, hrot] at h1 h2 ⊢
    simp only [frameCurl, hd]
    simp only [hτ, hrot, mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨hτs, hτe⟩ := hone hn hp hn1 hp1 hrel
  obtain ⟨hτs', hτe'⟩ := hone hn' hp' hn'1 hp'1 hrel'
  set σ : Fin 3 → M → ℝ := fun l y => τ n p l y - τ n' p' l y with hσ
  have hσ0 : ∀ x ∉ K, ∀ l, σ l x = 0 := by
    intro x hx l
    have h1 : n =ᶠ[𝓝 x] n' := eventually_of_notMem_isCompact hK heq hx
    have h2 : p =ᶠ[𝓝 x] p' := eventually_of_notMem_isCompact hK hpeq hx
    have h3 : rot n =ᶠ[𝓝 x] rot n' := h1.mono fun y hy => by simp only [hrot, hy]
    simp only [hσ, hτ, heq x hx, (areaPrimitive_congr (e := e) h3 h2 l).self_of_nhds, sub_self]
  have hσe : ∀ k x, frameCurl he σ k x =
      frameCurl he (τ n p) k x - frameCurl he (τ n' p') k x := by
    intro k x
    have hd : ∀ i l, frameDeriv e i (σ l) x =
        frameDeriv e i (τ n p l) x - frameDeriv e i (τ n' p' l) x := fun i l =>
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
        (((hτs l x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          ((hτs' l x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    simp only [frameCurl, hd]
    simp only [hσ, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [← sub_eq_zero, ← integral_sub (integrable_sum_mul_areaComponent_sub he hη hn hn' hK heq)
    (integrable_sum_mul_areaComponent_sub he hη hp hp' hK hpeq),
    ← integral_sum_mul_frameCurl_eq_zero he hη (fun l => (hτs l).sub (hτs' l)) hcl hK hσ0]
  congr 1
  funext x
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hσe, ← hτe, ← hτe']
  ring

end Difference

section SameManifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {e e' f : Fin 3 → (x : M) → TangentSpace I x}

/-- The difference of two degrees as one integral, evaluated on the frame `f`. -/
theorem degree_sub_eq_integral [MeasurableSpace M] [BorelSpace M] (o : Manifold.Orientation I M)
    (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (ho : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {v v' : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (hv' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v' x⟩ : TangentBundle I M))) (hv'0 : ∀ x, v' x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hv2 : ∀ x ∉ K, direction he v x 2 = 0)
    (hv'2 : ∀ x ∉ K, direction he v' x 2 = 0) :
    IsTuraevClass.degree o he θ v - IsTuraevClass.degree o he θ v' =
      (4 * π)⁻¹ * ∫ x, ∑ k : Fin 3, angularForm I θ x (fun _ => f k x) *
        (areaComponent f (direction he v) (k + 1) (k + 2) x
          - areaComponent f (direction he v') (k + 1) (k + 2) x) ∂frameVolume f := by
  have hn := contMDiff_direction he v hv hv0
  have hn' := contMDiff_direction he v' hv' hv'0
  have hη := fun l => contMDiff_angularForm_frame hf hθ l
  rw [degree_eq_integral_of_horizontal o hf ho he hθ hv hv0 hK hv2,
    degree_eq_integral_of_horizontal o hf ho he hθ hv' hv'0 hK hv'2, ← mul_sub,
    ← integral_sub (integrable_sum_mul_areaComponent hf hη hn hK hv2)
      (integrable_sum_mul_areaComponent hf hη hn' hK hv'2)]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]

/-- **The difference of two degrees does not see the frame.**  Two positive frames give two
fields which agree outside a compact set the same difference of degrees, if both fields are
horizontal outside a compact set in each of them. -/
theorem degree_sub_eq_of_eqOn (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {v v' : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (hv' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v' x⟩ : TangentBundle I M))) (hv'0 : ∀ x, v' x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hv2 : ∀ x ∉ K, direction he v x 2 = 0)
    (hv'2 : ∀ x ∉ K, direction he v' x 2 = 0) {L : Set M} (hL : IsCompact L)
    (hu2 : ∀ x ∉ L, direction he' v x 2 = 0) (hu'2 : ∀ x ∉ L, direction he' v' x 2 = 0)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hvv' : EqOn v v' K₀ᶜ) :
    IsTuraevClass.degree o he θ v - IsTuraevClass.degree o he θ v' =
      IsTuraevClass.degree o he' θ v - IsTuraevClass.degree o he' θ v' := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [degree_sub_eq_integral o he ho he hθ hv hv0 hv' hv'0 hK hv2 hv'2,
    degree_sub_eq_integral o he ho he' hθ hv hv0 hv' hv'0 hL hu2 hu'2]
  exact congrArg _ (integral_sum_mul_areaComponent_sub_eq_of_smul he
    (fun l => contMDiff_angularForm_frame he hθ l) (frameCurl_angularForm_eq_zero he hθ hθ1)
    (contMDiff_direction he v hv hv0) (contMDiff_direction he v' hv' hv'0)
    (contMDiff_direction he' v hv hv0) (contMDiff_direction he' v' hv' hv'0)
    (fun x => dotProduct_direction_self he v (hv0 x))
    (fun x => dotProduct_direction_self he v' (hv'0 x))
    (fun x => dotProduct_direction_self he' v (hv0 x))
    (fun x => dotProduct_direction_self he' v' (hv'0 x))
    (a := fun i x k => he.coeff k x (e' i x)) (fun i => contMDiff_coeff_frame he he' i)
    (fun x => dotProduct_cross_coeff_frame_pos he he' _ ((ho x).trans (ho' x).symm))
    (fun x => exists_direction_eq_smul_sum he he' v (hv0 x))
    (fun x => exists_direction_eq_smul_sum he he' v' (hv'0 x)) hK₀
    (fun _ hx => direction_congr he (hvv' hx)) (fun _ hx => direction_congr he' (hvv' hx)))

end SameManifold

section Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}

/-- **The relative degree is local.**  Let `v`, `v'` be fields on `M` which agree outside the
image of a compact set of an open piece `P`, and `u`, `u'` their restrictions to the piece up to
positive multiples, each pair horizontal outside a compact set in the frame of its manifold.
Then the difference of the degrees of `v`, `v'` is that of `u`, `u'`.  The two frames need not
share a plane. -/
theorem degree_sub_eq_of_isOpenEmbedding (o : Manifold.Orientation (𝓡 3) M)
    (oP : Manifold.Orientation (𝓡 3) P)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ z, ((he'.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun z)
    {ψ : P → M} (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hψo : Topology.IsOpenEmbedding ψ)
    (hψp : oP.Preserves o ψ)
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {v v' : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))) (hv0 : ∀ x, v x ≠ 0)
    (hv' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v' x⟩ : TangentBundle (𝓡 3) M))) (hv'0 : ∀ x, v' x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hv2 : ∀ x ∉ K, direction he v x 2 = 0)
    (hv'2 : ∀ x ∉ K, direction he v' x 2 = 0)
    {u u' : (z : P) → TangentSpace (𝓡 3) z}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun z => (⟨z, u z⟩ : TangentBundle (𝓡 3) P))) (hu0 : ∀ z, u z ≠ 0)
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun z => (⟨z, u' z⟩ : TangentBundle (𝓡 3) P))) (hu'0 : ∀ z, u' z ≠ 0)
    {L : Set P} (hL : IsCompact L) (hu2 : ∀ z ∉ L, direction he' u z 2 = 0)
    (hu'2 : ∀ z ∉ L, direction he' u' z 2 = 0)
    (huv : ∀ z, ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) ψ z (u z) = c • v (ψ z))
    (huv' : ∀ z, ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) ψ z (u' z) = c • v' (ψ z))
    {K₀ : Set P} (hK₀ : IsCompact K₀) (hvv' : ∀ x ∉ ψ '' K₀, v x = v' x) :
    IsTuraevClass.degree o he θ v - IsTuraevClass.degree o he θ v' =
      IsTuraevClass.degree oP he' (θ ∘ ψ) u - IsTuraevClass.degree oP he' (θ ∘ ψ) u' := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have hbij : ∀ z, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ z) := fun z => by
    obtain ⟨A, hA, -⟩ := hψp z
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) ψ z) = ⇑A from funext fun w => (hA w).symm]
    exact A.bijective
  set f : Fin 3 → (z : P) → TangentSpace (𝓡 3) z :=
    fun i => mpullback (𝓡 3) (𝓡 3) ψ (e i) with hfdef
  have hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ :=
    isLocalFrameOn_mpullback_of_bijective he hψ hbij
  have hof : ∀ z, ((hf.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun z :=
    fun z => orientation_mpullback_eq finrank_euclideanSpace_fin (hψp z) (ho _)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (θ ∘ ψ) := hθ.comp hψ
  -- directions in the pulled back frame
  have hdir : ∀ {w : (z : P) → TangentSpace (𝓡 3) z} {w' : (x : M) → TangentSpace (𝓡 3) x},
      (∀ z, ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) ψ z (w z) = c • w' (ψ z)) →
      direction hf w = direction he w' ∘ ψ := by
    intro w w' h
    funext z
    obtain ⟨c, hc, hz⟩ := h z
    have : Nonempty P := ⟨z⟩
    obtain ⟨j, hj, hsrc, -, hid⟩ :=
      exists_identification_of_isOpenEmbedding (e := e) hψ hψo hbij
    refine direction_eq_of_coeff_eq_mul he hf hc fun i => ?_
    have h' := hid.coeff_mfderiv (he := he) (he' := hf) (hsrc ▸ mem_univ z) i (w z)
    rw [hj] at h'
    rw [← h', hz, map_smul, smul_eq_mul]
  have hzero : ∀ x ∉ ψ '' K₀, ∀ i j,
      areaComponent e (direction he v) i j x = areaComponent e (direction he v') i j x :=
    fun x hx i j => (areaComponent_congr (eventually_of_notMem_isCompact (hK₀.image hψ.continuous)
      (fun y hy => direction_congr he (hvv' y hy)) hx) i j).self_of_nhds
  have hda : direction hf u = direction he v ∘ ψ := hdir huv
  have hda' : direction hf u' = direction he v' ∘ ψ := hdir huv'
  have hfeq : ∀ z ∉ K₀, direction hf u z = direction hf u' z := fun z hz => by
    rw [hda, hda']
    exact direction_congr he (hvv' _ fun h => hz ((hψo.injective.mem_set_image).1 h))
  -- outside the compact set the two fields of the piece have one direction in any frame
  have hpeq : ∀ z ∉ K₀, direction he' u z = direction he' u' z := fun z hz => by
    obtain ⟨c, hc, h⟩ := huv z
    obtain ⟨c', hc', h'⟩ := huv' z
    have h3 : u z = (c / c') • u' z := (hbij z).1 (by
      rw [map_smul, h, h', smul_smul, div_mul_cancel₀ _ hc'.ne',
        hvv' _ fun hh => hz ((hψo.injective.mem_set_image).1 hh)])
    exact direction_eq_of_coeff_eq_mul he' he' (div_pos hc hc') fun i => by
      rw [h3, map_smul, smul_eq_mul]
  have hn := contMDiff_direction he v hv hv0
  have hn' := contMDiff_direction he v' hv' hv'0
  have hint : Integrable (fun x => ∑ k : Fin 3, angularForm (𝓡 3) θ x (fun _ => e k x) *
      (areaComponent e (direction he v) (k + 1) (k + 2) x
        - areaComponent e (direction he v') (k + 1) (k + 2) x)) (frameVolume e) :=
    integrable_sum_mul_areaComponent_sub he (fun l => contMDiff_angularForm_frame he hθ l) hn hn'
      (hK₀.image hψ.continuous) fun x hx => direction_congr he (hvv' x hx)
  rw [degree_sub_eq_integral o he ho he hθ hv hv0 hv' hv'0 hK hv2 hv'2,
    degree_sub_eq_integral oP hf hof he' hφ hu hu0 hu' hu'0 hL hu2 hu'2,
    integral_eq_sum_of_isOpenEmbedding (e := e) (ι := Unit) (ψ := fun _ => ψ)
      (fun _ => hψ) (fun _ => hψo) (fun _ => hbij)
      (fun a b h => absurd (Subsingleton.elim a b) h) hint fun x hx => by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hzero x (fun h => hx () (image_subset_range _ _ h)), sub_self, mul_zero],
    Fintype.sum_unique]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    (integral_sum_mul_areaComponent_sub_eq_of_smul hf
      (fun l => contMDiff_angularForm_frame hf hφ l)
      (frameCurl_angularForm_eq_zero hf hφ fun z => hθ1 _)
      (contMDiff_direction hf u hu hu0) (contMDiff_direction hf u' hu' hu'0)
      (contMDiff_direction he' u hu hu0) (contMDiff_direction he' u' hu' hu'0)
      (fun x => dotProduct_direction_self hf u (hu0 x))
      (fun x => dotProduct_direction_self hf u' (hu'0 x))
      (fun x => dotProduct_direction_self he' u (hu0 x))
      (fun x => dotProduct_direction_self he' u' (hu'0 x))
      (a := fun i x k => hf.coeff k x (e' i x)) (fun i => contMDiff_coeff_frame hf he' i)
      (fun x => dotProduct_cross_coeff_frame_pos hf he' _ ((hof x).trans (ho' x).symm))
      (fun x => exists_direction_eq_smul_sum hf he' u (hu0 x))
      (fun x => exists_direction_eq_smul_sum hf he' u' (hu'0 x)) hK₀ hfeq hpeq))
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V},
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g (ψ z) → ∀ i,
      frameDeriv f i (g ∘ ψ) z = frameDeriv e i g (ψ z) := fun {V} _ _ {g} hg i => by
    unfold frameDeriv
    rw [mfderiv_comp z hg ((hψ z).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) g (ψ z)) (mfderiv_mpullback_of_bijective (hbij z) (e i))
  have hang : ∀ k, angularForm (𝓡 3) (θ ∘ ψ) z (fun _ => f k z) =
      angularForm (𝓡 3) θ (ψ z) (fun _ => e k (ψ z)) := fun k => by
    rw [angularForm_apply_frame θ k (ψ z), ← hd (hθ.mdifferentiableAt (by simp)) k]
    exact angularForm_apply_frame (e := f) (θ ∘ ψ) k z
  simp only [hang, areaComponent, hda, hda', hd ((hn (ψ z)).mdifferentiableAt (by simp)),
    hd ((hn' (ψ z)).mdifferentiableAt (by simp)), Function.comp_apply]

end Embedding

end SeibergWitten.Cylinder

end
