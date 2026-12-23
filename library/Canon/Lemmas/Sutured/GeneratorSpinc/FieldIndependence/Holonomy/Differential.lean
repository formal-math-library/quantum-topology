/-
The exchange of two side flows is smooth and keeps the sense of the low level off the feet.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Frames

/-!
# The differential of the exchange

Near a point of the low level which reaches the middle one the exchange is made of two crossing
point maps, so it is smooth.  A field in front of the coordinate frame of either level gives a
positive frame, whichever of the two fields it is, so the differential has positive determinant.

## Main results

* `Sutured.Slides.IsSideFlow.contMDiffAt_exchange`.
* `Sutured.Slides.IsSideFlow.det_exchange_pos`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.Slides.IsSideFlow

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g g' : M → ℝ} {Θ Θ' : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {ι : S → M}
  {C : Fin d → Circle → S} {a a' : Fin d → M} {c : ℝ} {F : Set M} [ChartedSpace ℂ F]
  {ψ : F → F} {y : F}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A function that is constant along a map has a differential which kills the map's. -/
theorem mfderiv_apply_of_comp_eq_const {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    {k : T → M} {f : M → ℝ} {r : ℝ} {x : T} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hk : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) k x) (he : ∀ᶠ t in 𝓝 x, f (k t) = r) (e : ℂ) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (k x) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) k x e)) = 0 := by
  have h1 := mfderiv_comp_apply x ((hf _).mdifferentiableAt (by simp)) hk e
  refine h1.symm.trans ?_
  rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (f ∘ k) x = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ => r) x from
    EventuallyEq.mfderiv_eq he, mfderiv_const]
  rfl

omit [ChartedSpace ℂ S] in
/-- The exchange is smooth where it is made of crossing points. -/
theorem contMDiffAt_exchange (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hc : -1 < c) (hc0 : c ≤ 0) (hca : ∀ i, c < g (a i)) (hca' : ∀ i, c < g' (a' i))
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c)
    (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (Subtype.val : F → M))
    (hjr : ∀ z : F, ∃ π : M → ℂ,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (z : M) ∧ ∀ᶠ x in 𝓝 z, π x.1 = chartAt ℂ z x)
    (hψc : ContinuousAt ψ y) (hy : ∃ t, g (Θ t y) = 0)
    (hψ : ∀ᶠ x : F in 𝓝 y, (ψ x : M) = levelPoint g' Θ' c (levelPoint g Θ 0 x)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ y ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
        (fun x : F => levelPoint g' Θ' c (levelPoint g Θ 0 x)) y := by
  obtain ⟨hyi, hyc⟩ := (hF y).1 y.2
  obtain ⟨w, hw, hwy, -⟩ := H.exists_crossing hc hc0 hca hyi hyc hy
  obtain ⟨hwi, hw0⟩ := H'.range_eq.subset (mem_range_self w)
  have hv : v y ≠ 0 := H.field_ne_zero_of_exists_time hc hca (hyc.trans_le hc0)
    ⟨0, by rw [H.flow.map_zero, hyc]⟩
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun x : F => levelPoint g Θ 0 x) y :=
    (H.flow.contMDiffAt_flow_levelTime hyi hv hy).comp y hj.contMDiffAt
  have hL' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (levelPoint g' Θ' c) (levelPoint g Θ 0 y) :=
    hwy ▸ H'.flow.contMDiffAt_flow_levelTime hwi (H'.field_ne_zero_of_eq_zero hw0)
      ((H'.exists_time_iff_not_mem_range hc hc0 hca' w).2 hw)
  have hk := hL'.comp y hL
  refine ⟨contMDiffAt_iff_target.2 ⟨hψc, ?_⟩, hk⟩
  obtain ⟨π, hπ, hπe⟩ := hjr (ψ y)
  have hval : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun x => (ψ x : M)) y :=
    hk.congr_of_eventuallyEq hψ
  refine (hπ.comp y hval).congr_of_eventuallyEq ?_
  filter_upwards [hψc.eventually hπe] with x hx
  simp [hx]

/-- **The exchange keeps the sense of the low level.** -/
theorem det_exchange_pos (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hc : -1 < c) (hc0 : c ≤ 0) (hca : ∀ i, c < g (a i)) (hca' : ∀ i, c < g' (a' i))
    (hgg : ∀ q, g q = c → g' =ᶠ[𝓝 q] g)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hpos : ∀ z, IsPositiveFrame o (ι z) ![v (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I])
    (hpos' : ∀ z, IsPositiveFrame o (ι z) ![v' (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I])
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c)
    (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (Subtype.val : F → M))
    (hjpos : ∀ z : F, IsPositiveFrame o (z : M) ![v z,
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z Complex.I])
    (hjr : ∀ z : F, ∃ π : M → ℂ,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (z : M) ∧ ∀ᶠ x in 𝓝 z, π x.1 = chartAt ℂ z x)
    (hψc : ContinuousAt ψ y) (hy : ∃ t, g (Θ t y) = 0)
    (hψ : ∀ᶠ x : F in 𝓝 y, (ψ x : M) = levelPoint g' Θ' c (levelPoint g Θ 0 x)) :
    0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y) := by
  obtain ⟨hψs, hks⟩ := H.contMDiffAt_exchange H' hc hc0 hca hca' hF hj hjr hψc hy hψ
  obtain ⟨hyi, hyc⟩ := (hF y).1 y.2
  obtain ⟨w, hw, hwy, -⟩ := H.exists_crossing hc hc0 hca hyi hyc hy
  obtain ⟨hwi, hw0⟩ := H'.range_eq.subset (mem_range_self w)
  have h := H.flow
  have h' := H'.flow
  have hv : v y ≠ 0 := H.field_ne_zero_of_exists_time hc hca (hyc.trans_le hc0)
    ⟨0, by rw [h.map_zero, hyc]⟩
  have hex' : ∃ t, g' (Θ' t (ι w)) = c := (H'.exists_time_iff_not_mem_range hc hc0 hca' w).2 hw
  set z := levelPoint g Θ 0 (y : M)
  set A := fun u : TangentSpace (𝓡∂ 3) (y : M) =>
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ 0) y u
  set x₁ := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : F → M) y (1 : ℂ)
  set x₂ := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : F → M) y Complex.I
  have h1 : IsPositiveFrame o z ![v z, A x₁, A x₂] :=
    h.isPositiveFrame_levelPoint hyi hv hy (hjpos y)
  -- from one field to the other on the middle level
  have h2 : IsPositiveFrame o z ![v' z, A x₁, A x₂] := by
    have hgv : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g z (v z)) :=
      h.mfderiv_pos z (h.field_flow_ne_zero hv _)
    have hgv' : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g z (v' z)) := by
      rw [← hwy] at hgv ⊢
      have hk : ∀ e : ℂ, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (ι w)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι w e)) = 0 :=
        mfderiv_apply_of_comp_eq_const h.contMDiff_height
          ((hι w).mdifferentiableAt (by simp))
          (Eventually.of_forall fun x => (H.range_eq.subset (mem_range_self x)).2)
      exact apply_pos_of_isPositiveFrame _ hgv (hk 1) (hk Complex.I) (hpos w) (hpos' w)
    exact isPositiveFrame_congr_kernel _ hgv hgv' (h.mfderiv_height_levelPoint hyi hv hy x₁)
      (h.mfderiv_height_levelPoint hyi hv hy x₂) h1
  have hzi : z ∈ (𝓡∂ 3).interior M := hwy ▸ hwi
  have hzv : v' z ≠ 0 := hwy ▸ H'.field_ne_zero_of_eq_zero hw0
  have hzt : ∃ t, g' (Θ' t z) = c := hwy ▸ hex'
  have h3 := h'.isPositiveFrame_levelPoint hzi hzv hzt h2
  -- from the other field to the first one on the low level
  set p := levelPoint g' Θ' c z
  have hpy : (ψ y : M) = p := hψ.self_of_nhds
  have hge := hgg p (hpy ▸ ((hF _).1 (ψ y).2).2)
  have hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' p = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p := hge.mfderiv_eq
  have hvp : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' p (v p)) := by
    rw [hd]
    exact h.mfderiv_pos p (H.field_ne_zero_of_exists_time hc hca
      ((hpy ▸ ((hF _).1 (ψ y).2).2 : g p = c).trans_le hc0)
      ⟨0, by rw [h.map_zero, ← hpy]; exact ((hF _).1 (ψ y).2).2⟩)
  have h4 := isPositiveFrame_congr_kernel _ (h'.mfderiv_pos p (h'.field_flow_ne_zero hzv _)) hvp
    (h'.mfderiv_height_levelPoint hzi hzv hzt (A x₁))
    (h'.mfderiv_height_levelPoint hzi hzv hzt (A x₂)) h3
  -- the chain rule
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y
  set J : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : F → M) (ψ y)
  have hchain : ∀ e : ℂ, (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g' Θ' c) z
      (A (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : F → M) y e))) = J (D e) := fun e => by
    have hLd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ 0) y :=
      (h.contMDiffAt_flow_levelTime hyi hv hy).mdifferentiableAt (by simp)
    have hjd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : F → M) y :=
      (hj y).mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply (f := fun x : F => levelPoint g Θ 0 x) y
      ((h'.contMDiffAt_flow_levelTime hzi hzv hzt).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g' Θ' c) z)
      (hLd.comp y hjd) e
    have e2 := mfderiv_comp_apply (g := levelPoint g Θ 0) (f := (Subtype.val : F → M)) y hLd hjd e
    have e3 := mfderiv_comp_apply (g := (Subtype.val : F → M)) (f := ψ) y
      ((hj _).mdifferentiableAt (by simp)) (hψs.mdifferentiableAt (by simp)) e
    refine (congrArg _ e2.symm).trans (e1.symm.trans (Eq.trans ?_ e3))
    exact DFunLike.congr_fun (show mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3)
        (levelPoint g' Θ' c ∘ fun x : F => levelPoint g Θ 0 x) y =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ((Subtype.val : F → M) ∘ ψ) y from
        (EventuallyEq.mfderiv_eq (show (Subtype.val : F → M) ∘ ψ =ᶠ[𝓝 y]
          levelPoint g' Θ' c ∘ fun x : F => levelPoint g Θ 0 x from hψ)).symm) e
  have hsplit : ∀ e : ℂ, J e = e.re • J 1 + e.im • J Complex.I := fun e => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h5 : IsPositiveFrame o (ψ y : M) ![v (ψ y : M),
      (show TangentSpace (𝓡∂ 3) (ψ y : M) from (D 1).re • J 1 + (D 1).im • J Complex.I),
      (show TangentSpace (𝓡∂ 3) (ψ y : M) from
        (D Complex.I).re • J 1 + (D Complex.I).im • J Complex.I)] := by
    refine (isPositiveFrame_congr hpy.symm fun i => ?_).1 h4
    fin_cases i
    · exact congrArg (fun r => (show E3 from v r)) hpy.symm
    · exact (hchain 1).trans (hsplit _)
    · exact (hchain Complex.I).trans (hsplit _)
  have hdet : D.det = (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re := by
    show LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
    ring
  exact lt_of_lt_of_eq ((isPositiveFrame_combine_iff (hjpos (ψ y))).1 h5) hdet.symm

end Sutured.Slides.IsSideFlow

end
