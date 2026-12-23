/-
Solutions with the clock of a page have small spinors where the clock is.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LocalCurvature
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTimes

/-!
# Solutions with the clock of a page

We compare solutions for large multiples of one field. Some of them pass a known page outside the
plug. The other ones need not pass a page, and nothing is known about them at late times. If their
clock near this page does not stay behind, then their spinors are small somewhere near this page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsPassed.eventually_exists_mem`
* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_mem`: for all fine fields.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsFlowOn Weight)
open SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface (curvatureMean)
open scoped ContDiff Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Local

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {ε ε₀ D R : ℝ} {x : SymmetricProductSpace S g} {k : ℕ} {σ : ℂ}

omit [T2Space M] in
/-- Means of the curvature do not change if the frame and the field change off the one-form. -/
private theorem curvatureMean_eq_of_isSameOn {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : M) → TangentSpace (𝓡 3) y} {v v' : M → Fin 3 → ℝ} {U : Set M}
    (h : IsSameOn he he' u u' v v' U) {η : M → Fin 3 → ℝ} (hη : ∀ y ∉ U, η y = 0) (b : ℝ → ℝ)
    (z : ℝ → MonopoleFloer.Field M) : curvatureMean he u b η z = curvatureMean he' u' b η z := by
  refine integral_congr_ae (.of_forall fun t => congrArg (b t * ·) ?_)
  have h1 (a : M → Fin 3 → ℝ) (y : M) (hy : y ∉ U) : η y ⬝ᵥ a y = 0 := by simp [hη y hy]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (h1 _)).symm.trans (Eq.trans ?_
    (setIntegral_eq_integral_of_forall_compl_eq_zero (h1 _)))
  rw [h.restrict_eq subset_rfl]
  refine setIntegral_congr_fun h.isOpen.measurableSet fun y hy => ?_
  exact congrArg (η y ⬝ᵥ ·) (funext fun k => h.starCurvature_eq hy (z t).1 k)

/-- **Solutions with the clock of a page** have small spinors where the clock is, if the solutions
`z r` pass this page. -/
theorem PlugField.IsPassed.eventually_exists_mem {z : ℝ → ℝ → MonopoleFloer.Field M}
    {G : ExactField o} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} (h : F.IsPassed he u G.field ε ε₀ D R x k σ z)
    (hT : 6 < T) (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hA : IsClosed A) (hFA : F.handles ⊆ A)
    (hAF : Disjoint A (F.inner ε)) (heG : e = G.frame)
    (hG : ∀ y ∉ A, G.field y = F.field y ∧ ∀ k, e k y = F.frame k y)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (b : Weight) {η : M → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hηF : tsupport η ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) {O : Set (ℝ × M)}
    (hO : IsOpen O) (hηO : tsupport b.1 ×ˢ tsupport η ⊆ O)
    (hb : F.planeIntegral he (fun t y => b.1 t • η y, 0) σ = -1) :
    ∀ᶠ r in atTop, ∀ z', F.IsPageLine he u G.field ε₀ D R r x k (z r) →
      IsFlowOn he u (fun _ _ => (r • G.field, 0)) univ z' →
      (∀ s t, s ≤ t → ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 z' t) ^ 2 ≤ D * r) →
      curvatureMean he u b.1 η (z r) - 2 * π ≤ curvatureMean he u b.1 η z' →
      ∃ q ∈ O,
        ‖alphaPart (F.field q.2) (direction he u q.2) ((√r)⁻¹ • (z' q.1).2 q.2)‖ ^ 2 < 3 / 4 := by
  by_contra hr
  obtain ⟨r, hr, h'⟩ := exists_seq_forall_of_frequently (not_eventually.1 hr)
  simp only [not_forall, not_exists, not_and, not_lt] at h'
  choose z' hz hf hE hτ hO' using h'
  obtain ⟨φ, Q, hφ, hQd, hQr, hQz, hQ, hQσ⟩ := h r hr hz
  have hAi : A ⊆ (F.inner ε)ᶜ := hAF.subset_compl_right
  have hr' := hr.comp hφ.tendsto_atTop
  -- an open set near the support of the one-form
  obtain ⟨J, V, -, hV, hbJ, hηV, hJV⟩ := generalized_tube_lemma b.2.2.isCompact
    (isClosed_tsupport η).isCompact hO hηO
  let B := {q : ℂ × ℝ | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}
  have hB : B ⊆ F.back.source := fun q hq => by
    have h1 := (F.mem_back_source_of_mem (σ₀ := q.2 * I) (by simpa [B] using hq) hT q.1).1
    rwa [im_ofReal_mul, I_im, mul_one] at h1
  have hU : IsOpen (V ∩ F.back '' B) :=
    hV.inter (F.back.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_snd) hB)
  have hUA {y : M} (hy : y ∈ F.back '' B) : y ∉ (F.inner ε)ᶜ := fun h1 => by
    obtain ⟨q, hq, rfl⟩ := hy
    exact disjoint_left.1 hQ.disjoint h1 (.inl (F.back.map_source (hB hq)))
  obtain ⟨K, hK, hηK, hKU⟩ := exists_compact_between (isClosed_tsupport η).isCompact hU
    (subset_inter hηV hηF)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3)
    (isClosed_tsupport η) hηK
  have hχU : tsupport χ ⊆ V ∩ F.back '' B :=
    (closure_minimal (s := Function.support χ)
      (fun y hy => not_not.1 fun h => hy (hχ0 y h)) hK.isClosed).trans hKU
  have hχη : (fun y => χ y • η y) = η := funext fun y => by
    by_cases hy : y ∈ tsupport η
    · rw [(hχ1.self_of_nhdsSet) y hy, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  -- the other solutions
  have hdir := ExactField.direction_eq (G := F.toExactField) hu1
  set uF : (y : M) → TangentSpace (𝓡 3) y := fun y => F.vector (direction he u y) y
  have hsm (i : ℕ) : IsSmoothFamily (scaledPath (r (φ i)) (z' (φ i))) :=
    ⟨(hf (φ i)).1.1, ((√(r (φ i)))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (hf (φ i)).1.2⟩
  choose τ hτ' using fun i => exists_isWindingForm (he := F.isFrame) (u := uF) (hdir.symm ▸ hu)
    (fun y => by rw [hdir, hu1]) F.contMDiff (hsm i)
  let P : PathSequence o := ⟨fun _ => F.toExactField, direction he u, r ∘ φ, _, τ, hu, hu1, hr', hτ'⟩
  have hP : ∀ᶠ i in atTop, ∀ S, IsPathOn F.isFrame uF F.field 0 (r (φ i)) D S Aᶜ (P.path i) := by
    filter_upwards [hr'.eventually ((isMovingField_const G A).eventually_isPathOn hA hFA he heG
      (fun y hy => ⟨fun _ => (hG y hy).1, (hG y hy).2⟩) hu hu1 D)] with i hi S
    have h2 (t : ℝ) : stoppedField (fun _ => G) G G 0 t = G.field := funext fun y => by
      simp [stoppedField]
    exact hi 0 le_rfl _ (by simp only [h2]; exact hf (φ i)) (hE (φ i)) S
  have h1 := PlugField.tendsto_curvatureMean_sub_planeIntegral hT hu hu1 hU inter_subset_right
    χ.contMDiff hχU hη b.2.1 b.2.2 (P := P) (D := D) (fun _ => rfl) rfl (fun S => by
      filter_upwards [hP, hr'.eventually_ge_atTop 0] with i h1 h2
      exact (h1 (max S 1)).mono h2 le_rfl (fun y hy h => hUA hy.2 (hAi h)) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)) (.of_forall fun i t ht y hy => by
      change ¬‖alphaPath F.isFrame uF F.field (P.path i) t y‖ ^ 2 < 3 / 4
      rw [alphaPath, hdir]
      exact (hO' (φ i) (t, y) (hJV ⟨hbJ ht, hy.1⟩)).not_gt) hQ hQd hσ hQσ
  -- the clocks
  have hs : IsSameOn he F.isFrame u uF G.field F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy => (hG y hy).2, fun y _ => by rw [hdir], fun y hy => (hG y hy).1⟩
  have hclock (r : ℝ) (z : ℝ → MonopoleFloer.Field M) : curvatureMean F.isFrame uF b.1 η
      (scaledPath r z) = curvatureMean he u b.1 η z :=
    (curvatureMean_eq_of_isSameOn hs (fun y hy => image_eq_zero_of_notMem_tsupport fun h =>
      hUA (hηF h) (hAi (not_not.1 hy))) b.1 z).symm
  have hb' : F.planeIntegral F.isFrame (fun t y => b.1 t • η y, 0) σ = -1 := by
    refine (integral_congr_ae (.of_forall fun w => ?_)).trans hb
    exact PathForm.apply_congr F.isFrame he _ (fun k => ((hG _ fun h2 =>
      hQ.backMap_notMem (q := (2 + I * σ, w))
        (by simpa using (F.mem_back_source_of_mem hσ hT w).1) (hAi h2)).2 k).symm) _ _
  have hχη' : (fun (t : ℝ) y => b.1 t • χ y • η y) = fun t y => b.1 t • η y :=
    funext fun t => congrArg (fun η : M → Fin 3 → ℝ => fun y => b.1 t • η y) hχη
  rw [hχη', hb'] at h1
  simp only [hχη, hQz, hQr] at h1
  have h4 := ge_of_tendsto' h1 (b := -(2 * π)) fun i => ?_
  · linarith [Real.pi_pos]
  · have h2 := hτ (φ i)
    rw [hclock, hclock, Function.comp_apply]
    linarith

end Local

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Solutions with the clock of a page** have small spinors where the clock is. The page is the
one that the lines of a generator pass, when they lead from this generator to the same one with one
point more of the short orbit. -/
theorem IsAligning.holds_exists_mem (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {k : ℕ}
    (hk : (k + 1 : ℕ) < T) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {ε₀ : ℝ}
    (hε₀ : (F 0).IsFine ε₀) (D₀ R₀ : ℝ) {X : (F 0).PageDisc} {O : Set (ℝ × M)} (Z : X.Clocks O)
    (hO : IsOpen O) (hO1 : O ⊆ (F 0).planeMap X.time '' (univ ×ˢ ball 0 (1 / 4))) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ {K : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {δ₁ η₁ : ℝ}
        {R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)}
        {x' : Fin g ⊕ Fin g → ℝ},
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → direction N.isFrame u = m →
        δ₁ ≤ 1 / 10 → R.IsPage x' Z → R.HasEnds x → N.IsStill η x' G →
        ∀ {x₁ x₂ z}, R.AreLines x ε₀ x₁ x₂ z → ∀ᶠ r in atTop, ∀ z',
          (F n).IsPageLine N.isFrame u G.field ε₀ D₀ R₀ r x k (z r) →
          IsFlowOn N.isFrame u (fun _ _ => (r • G.field, 0)) univ z' →
          (∀ s t, s ≤ t →
            ∫ t in s..t, fieldNorm N.frame 0 (MonopoleFloer.timeDeriv 1 z' t) ^ 2 ≤ D₀ * r) →
          let τ := curvatureMean N.isFrame u (Z.weight 2).1
            (gradientForm N.frame (Z.factor 2) Z.primitive)
          τ (z r) - 2 * π ≤ τ z' → ∃ q ∈ O,
            ‖alphaPart ((F n).field q.2) (m q.2) ((√r)⁻¹ • (z' q.1).2 q.2)‖ ^ 2 < 3 / 4 := by
  have hT := hD.lt
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 4 by norm_num)).and
    (hA.holds_isPassed hF hD hshort hx hk hκ hℓ hm hm1 hε₀ D₀ R₀ Z)).mono ?_
  rintro n d H μ B η N - ⟨⟨hd, hB, hμ, hε, hH, hFA, hAt, hAi⟩, h⟩ K C u G δ₁ η₁ R x' hu rfl hδ₁ hR
    hends hG x₁ x₂ z hz
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hGF (y : M) (hy : y ∉ A n) : G.field y = (F n).field y ∧
      ∀ k, N.frame k y = (F n).frame k y := by
    refine ⟨?_, N.frame_eq y hy⟩
    rw [← (N.field_eq_of_notMem (hA.isClosed n) hB0 hy).1,
      ← (R.isGuided.eventually_field_eq_of_notMem hμ.1 hy).self_of_nhds 0, hR.field_eq]
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  refine (h hu rfl hδ₁ hR hends hG hz).eventually_exists_mem hT hX (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hAi hG.frame_eq.symm hGF hm hm1 (Z.weight 2)
    (contMDiff_gradientForm (Z.contMDiff_factor 2) Z.contMDiff_primitive N.isFrame)
    ((tsupport_gradientForm_subset _ _ _).trans (hF.back_eq n ▸ Z.tsupport_factor_subset hT hO1 2))
    hO ((prod_mono_right (tsupport_gradientForm_subset _ _ _)).trans (Z.prod_subset 2)) ?_
  have h1 := (Z.planeIntegral_eq N.isFrame hX).2.2.1
    (by rw [sub_self, norm_zero]; linarith [Z.size_mem.1])
  rw [PlugField.planeIntegral, hF.backMap_eq n]
  exact neg_eq_iff_eq_neg.1 h1

end SeibergWitten.HeegaardPlug
