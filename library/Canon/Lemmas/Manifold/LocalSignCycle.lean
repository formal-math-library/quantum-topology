/-
The local sign of a map gives the local class of its affine simplices.
-/
import Canon.Lemmas.AlgebraicTopology.OpenSimplex
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Manifold.Orientation.LocalSign

/-!
# Affine simplices read through a map with a local sign

Let `f` be injective and continuous on an open set of `ℝⁿ` with values in an oriented
`n`-manifold, with no differentiability, and let it have the sign `s` at `q`. An affine simplex
around `q` with a positive frame, read through `f` and multiplied by `s`, represents the
orientation at `f q`: near `q` the map is deformed in the chart to an affine one, through maps
that take the value `f q` only at `q`.

## Main result

* `Manifold.Orientation.HasLocalSign.isLocalCycleAt`.
-/

open AlgebraicTopology Module Set Metric Filter
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {f : EuclideanSpace ℝ (Fin n) → M} {q : EuclideanSpace ℝ (Fin n)} {s : ℤ}

/-- An automorphism carries a positive frame to a frame of the sign with which it carries the
standard orientation. -/
private theorem exists_frame (w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hω : w.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (hA : s = 1 ∧ _root_.Orientation.map _ A ((Orientation.euclidean n).toFun q) = u ∨
      s = -1 ∧ _root_.Orientation.map _ A ((Orientation.euclidean n).toFun q) = -u) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, b i = A (r • w (finCongr finrank_euclideanSpace_fin i))) ∧
      (b.orientation = u ∧ s = 1 ∨ b.orientation = -u ∧ s = -1) := by
  set e : Fin n ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  let R : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.smulOfNeZero ℝ _ r hr.ne'
  have hR : 0 < LinearMap.det R.toLinearMap := by
    rw [show R.toLinearMap = r • LinearMap.id from LinearMap.ext fun v => rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have ho : ((w.reindex e).map (R.trans A)).orientation =
      _root_.Orientation.map _ A ((Orientation.euclidean n).toFun q) := by
    rw [Basis.orientation_map, Basis.orientation_reindex, hω, Orientation.map_trans_apply]
    refine congrArg _ ((_root_.Orientation.map_eq_iff_det_pos _ R ?_).2 hR)
    exact Fintype.card_fin _
  refine ⟨(w.reindex e).map (R.trans A), fun i => ?_, ?_⟩
  · simp [e, R]
  · rcases hA with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨ho.trans h₂, h₁⟩
    · exact Or.inr ⟨ho.trans h₂, h₁⟩

/-- **The local sign gives the local class.** An affine simplex around `q` with a positive frame,
read through an injective continuous map with the sign `s` at `q` and multiplied by `s`,
represents the orientation at the image of `q`. -/
theorem Orientation.HasLocalSign.isLocalCycleAt {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) (hf : ContinuousOn f D) (hi : InjOn f D) (h : o.HasLocalSign f q s)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = q) (w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hw : ∀ i, w i = a i.succ - a 0)
    (hω : w.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) :
    IsLocalCycleAt o (Finsupp.single (affineSimplexOn hf a ha) s) (f q) := by
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hop.exists_ball_homotopy
  set x := f q with hxdef
  set φ := extChartAt I x with hφ
  have hqD : q ∈ D := h₀ ▸ ha t₀
  -- the image point is interior
  have hW : IsOpen (D ∩ f ⁻¹' φ.source) :=
    hf.isOpen_inter_preimage hD (isOpen_extChartAt_source x)
  have hφx : x ∈ φ.source := mem_extChartAt_source x
  have htgt : φ.target ∈ 𝓝 (φ x) := by
    have hG : ContinuousOn (φ ∘ f) (D ∩ f ⁻¹' φ.source) :=
      (continuousOn_extChartAt x).comp (hf.mono inter_subset_left) fun _ hv => hv.2
    have hGi : InjOn (φ ∘ f) (D ∩ f ⁻¹' φ.source) := fun v hv v' hv' e =>
      hi hv.1 hv'.1 (φ.injOn hv.2 hv'.2 e)
    refine mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hG hGi).mem_nhds
      ⟨q, ⟨hqD, hφx⟩, rfl⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact φ.map_source hv.2
  have hx : I.IsInteriorPoint x :=
    ModelWithCorners.isInteriorPoint_iff.2 (mem_interior_iff_mem_nhds.2 htgt)
  -- a ball on which the deformation stays in the chart
  let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearEquiv
  let Q : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun v t =>
    φ x + Λ (K (projIcc 0 1 zero_le_one t, v))
  have hQc : ∀ t : ℝ, ∀ v ∈ ball q ε, ContinuousAt (fun z : _ × ℝ => Q z.1 z.2) (v, t) := by
    intro t v hv
    have hc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        ((projIcc 0 1 zero_le_one z.2 : ℝ), z.1)) (ball q ε ×ˢ univ) := by fun_prop
    have h1 := hK.comp hc fun z hz => ⟨(projIcc 0 1 zero_le_one z.2).2, hz.1⟩
    exact continuousAt_const.add (Λ.continuous.continuousAt.comp
      (h1.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hv, trivial⟩)))
  have hQq : ∀ t, Q q t = φ x := fun t => by
    simp [Q, (hK0 _ (projIcc 0 1 zero_le_one t).2 q (mem_ball_self hε)).2 rfl]
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ v ∈ ball q δ, v ∈ D ∧ f v ∈ φ.source ∧ v ∈ ball q ε ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Q v t ∈ φ.target) ∧ φ x + Λ (v - q) ∈ φ.target := by
    have h1 : ∀ᶠ v in 𝓝 q, ∀ t ∈ Icc (0 : ℝ) 1, Q v t ∈ φ.target := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      exact (hQc t q (mem_ball_self hε)).preimage_mem_nhds (by rw [hQq]; exact htgt)
    have h2 : ∀ᶠ v in 𝓝 q, φ x + Λ (v - q) ∈ φ.target :=
      (continuous_const.add (Λ.continuous.comp (continuous_id.sub continuous_const))
        ).continuousAt.preimage_mem_nhds (by simpa using htgt)
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
      ((hW.eventually_mem ⟨hqD, hφx⟩).and ((eventually_mem_set.2 (ball_mem_nhds q hε)).and
        (h1.and h2)))
    exact ⟨δ, hδ, fun v hv => ⟨(hsub v hv).1.1, (hsub v hv).1.2, (hsub v hv).2.1,
      (hsub v hv).2.2.1, (hsub v hv).2.2.2⟩⟩
  -- the simplex shrunk into the ball
  obtain ⟨R, hR, hRa⟩ := isBounded_iff_subset_ball q |>.1
    (isCompact_range (SingularSimplex.affine a).continuous).isBounded |>.imp fun R hR =>
      (⟨lt_of_le_of_lt dist_nonneg (mem_ball.1 (hR ⟨t₀, rfl⟩)), hR⟩ :
        0 < R ∧ range (SingularSimplex.affine a) ⊆ ball q R)
  obtain ⟨r, hr0, hr1, hrR⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * R ≤ δ :=
    ⟨min 1 (δ / R), lt_min one_pos (div_pos hδ hR), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans (div_mul_cancel₀ δ hR.ne').le⟩
  let a' : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k => q + r • (a k - q)
  have haff : ∀ t, SingularSimplex.affine a' t = q + r • (SingularSimplex.affine a t - q) := by
    intro t
    rw [← sub_eq_iff_eq_add', affine_sub_const_eq_sum, affine_sub_const_eq_sum, Finset.smul_sum]
    simp only [a', add_sub_cancel_left, smul_comm r]
  have ha'b : ∀ t, SingularSimplex.affine a' t ∈ ball q δ := fun t => by
    rw [haff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr0.le]
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 (hRa ⟨t, rfl⟩)) hr0) hrR
  have ha' : ∀ t, SingularSimplex.affine a' t ∈ D := fun t => (hball _ (ha'b t)).1
  have hoff : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) →
      SingularSimplex.affine a t ≠ q := fun t ⟨i, hi⟩ ht => by
    rw [← h₀] at ht
    rw [affine_injective_of_basis a w hw ht] at hi
    exact (ht₀ i).ne' hi
  have hoff' : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) →
      SingularSimplex.affine a' t ≠ q := fun t ht e => by
    rw [haff, add_eq_left, smul_eq_zero, sub_eq_zero] at e
    exact hoff t ht (e.resolve_left hr0.ne')
  -- first deformation: shrinking
  have hmem : ∀ p : stdSimplex ℝ (Fin (n + 1)) × unitInterval,
      q + (1 - (p.2 : ℝ) * (1 - r)) • (SingularSimplex.affine a p.1 - q) ∈ D := fun p => by
    obtain ⟨t', ht'⟩ := exists_affine_eq_add_smul_sub a t₀ p.1
      (r := 1 - (p.2 : ℝ) * (1 - r)) (by nlinarith [p.2.2.1, p.2.2.2])
      (by nlinarith [p.2.2.1, p.2.2.2])
    rw [h₀] at ht'
    exact ht' ▸ ha t'
  have hom₁ : HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hf a ha) (1 : ℤ))
      (Finsupp.single (affineSimplexOn hf a' ha') 1) := by
    refine homologousRel_single_ofMap_of_homotopy ({x}ᶜ : Set M)
      ⟨fun p => f (q + (1 - (p.2 : ℝ) * (1 - r)) • (SingularSimplex.affine a p.1 - q)),
        hf.comp_continuous (by fun_prop) hmem⟩ (fun t ht u e => ?_) (fun t => ?_) fun t => ?_
    · have h1 := hi (hmem (t, u)) hqD e
      have h2 : 0 < 1 - (u : ℝ) * (1 - r) := by nlinarith [u.2.1, u.2.2]
      rw [add_eq_left, smul_eq_zero] at h1
      exact hoff t ht (sub_eq_zero.1 (h1.resolve_left h2.ne'))
    · show f _ = f _
      simp
    · show f _ = f _
      rw [haff]
      simp
  -- second deformation: to the affine map
  let g' : EuclideanSpace ℝ (Fin n) → M := fun v => φ.symm (φ x + Λ (v - q))
  have hg' : ContinuousOn g' (ball q δ) :=
    (continuousOn_extChartAt_symm (I := I) x).comp (by fun_prop) fun v hv =>
      (hball v hv).2.2.2.2
  have hQmem : ∀ p : stdSimplex ℝ (Fin (n + 1)) × unitInterval,
      Q (SingularSimplex.affine a' p.1) p.2 ∈ φ.target := fun p =>
    (hball _ (ha'b p.1)).2.2.2.1 _ p.2.2
  have hom₂ : HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hf a' ha') (1 : ℤ))
      (Finsupp.single (affineSimplexOn hg' a' ha'b) 1) := by
    refine homologousRel_single_ofMap_of_homotopy ({x}ᶜ : Set M)
      ⟨fun p => φ.symm (Q (SingularSimplex.affine a' p.1) p.2),
        (continuousOn_extChartAt_symm (I := I) x).comp_continuous
          (continuous_iff_continuousAt.2 fun p => ?_) hQmem⟩ (fun t ht u e => ?_) (fun t => ?_)
      fun t => ?_
    · exact ContinuousAt.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ => Q z.1 z.2)
        (f := fun p : stdSimplex ℝ (Fin (n + 1)) × unitInterval =>
          (SingularSimplex.affine a' p.1, (p.2 : ℝ)))
        (hQc _ _ (hball _ (ha'b p.1)).2.2.1) (by fun_prop)
    · have e' : Q (SingularSimplex.affine a' t) u = φ x := by
        rw [← φ.right_inv (hQmem (t, u))]
        exact congrArg φ e
      simp only [Q, add_eq_left, map_eq_zero_iff _ Λ.injective] at e'
      exact hoff' t ht ((hK0 _ (projIcc 0 1 zero_le_one (u : ℝ)).2 _
        (hball _ (ha'b t)).2.2.1).1 e')
    · show f _ = φ.symm _
      have hv := hball _ (ha'b t)
      simp only [Q, Icc.coe_zero, projIcc_left]
      rw [(hK01 _ hv.2.2.1).1, map_sub]
      simp only [Λ, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.apply_symm_apply,
        add_sub_cancel]
      exact (φ.left_inv hv.2.1).symm
    · show g' _ = φ.symm _
      have hv := hball _ (ha'b t)
      simp only [g', Q, Icc.coe_one, projIcc_right]
      rw [(hK01 _ hv.2.2.1).2]
  -- the affine map
  have hqq : g' q = x := by simpa [g'] using φ.left_inv hφx
  have hL : HasFDerivAt (fun v => φ (g' v))
      (Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) q := by
    have h1 : HasFDerivAt (fun v => φ x + Λ (v - q))
        (Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) q := by
      have h2 : HasFDerivAt (fun v => v - q)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) q :=
        (hasFDerivAt_id q).sub_const q
      exact (HasFDerivAt.comp (g := Λ) (f := fun v => v - q) q
        (Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt h2).const_add
          (φ x)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds q hδ] with v hv
    exact φ.right_inv (hball v hv).2.2.2.2
  obtain ⟨b, hb, hbs⟩ := exists_frame w hω A hr0 hA
  have hloc : IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg' a' ha'b) s) x := by
    refine isLocalCycleAt_single_affineSimplexOn_of_eq finrank_euclideanSpace_fin hg'
      (ball_mem_nhds q hδ) hqq hx (fun v hv e => ?_) Λ hL a' ha'b t₀ ht₀
      (by rw [haff, h₀, sub_self, smul_zero, add_zero]) b (fun i k hk => ?_) s hbs
    · have e' := congrArg φ e
      rw [φ.right_inv (hball v hv).2.2.2.2] at e'
      simpa [sub_eq_zero] using e'
    · have hk' : k = (finCongr finrank_euclideanSpace_fin i).succ :=
        Fin.ext (by simpa using hk)
      subst hk'
      refine (hb i).trans ?_
      simp [a', Λ, hw, ← smul_sub]
  refine hloc.of_homologousRel ?_
  have h2 := ((hom₁.trans hom₂).zsmul s).symm
  rwa [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one] at h2

end Manifold

end
