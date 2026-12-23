import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Knot.GaussTransport
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BranchExtension
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.GermBlend
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves

/-!
# Extending a map of shadows to their neighbourhoods

Near a point of a regular projection the shadow is one curve or two transverse ones, which are
the axes of a chart. So a map of the shadow onto another system of curves, given branch by branch
and keeping the senses of the crossings, is near each point a map of charts, and these blend into
an orientation-preserving embedding of a neighbourhood of the whole shadow.

## Main result

* `Canon.SurfaceLink.exists_extension_near_shadow`.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold Topology ContDiff

namespace Canon

open SmoothDisc (cross)

/-- Whether a pair of vectors is a positive frame is decided by a multiple of its cross product. -/
theorem exists_isPositiveFrame_planeFrame_iff
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v w, IsPositiveFrame o (planeFrame v w) ↔ 0 < c * cross v w := by
  induction o using Module.Ray.ind with | h f hf =>
  set b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set b' := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  refine ⟨f b', (AlternatingMap.map_basis_ne_zero_iff b' f).2 hf, fun v w => ?_⟩
  have hd : b'.det (planeFrame v w) = cross v w := by
    have h : b'.det (planeFrame v w) = b.det ![v, w] := by
      rw [Basis.det_reindex]
      congr 1
    rw [h, Basis.det_apply, Matrix.det_fin_two]
    simp [b, Basis.toMatrix_apply, cross, mul_comm (w 0)]
  rw [isPositiveFrame_rayOfNeZero, ← hd]
  conv_lhs => rw [f.eq_smul_basis_det b']
  simp

/-- Of two independent vectors, one of the two orders gives a positive frame. -/
theorem isPositiveFrame_or_swap
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) :
    IsPositiveFrame o (planeFrame v w) ∨ IsPositiveFrame o (planeFrame w v) := by
  obtain ⟨c, hc, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  have hne : cross v w ≠ 0 := by
    intro h0
    simp only [cross] at h0
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (w 0) (-v 0) (plane_ext
      (by simp; ring) (by simp; linarith))
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h (w 1) (-v 1) (plane_ext
      (by simp; linarith) (by simp; ring))
    exact h.ne_zero 0 (plane_ext (by simpa using h2) (by simpa using h4))
  rw [hiff, hiff, show cross w v = -cross v w by simp [cross]; ring, mul_neg, neg_pos]
  exact (mul_ne_zero hc hne).lt_or_gt.symm

/-- The opposite order of a positive pair is not positive. -/
theorem not_isPositiveFrame_swap
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : IsPositiveFrame o (planeFrame v w)) :
    ¬IsPositiveFrame o (planeFrame w v) := by
  obtain ⟨c, -, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  rw [hiff, show cross w v = -cross v w by simp [cross]; ring, mul_neg]
  have := (hiff v w).1 h
  linarith

/-- Positive factors keep a pair positive. -/
theorem isPositiveFrame_planeFrame_smul_iff
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v w : EuclideanSpace ℝ (Fin 2)} :
    IsPositiveFrame o (planeFrame (a • v) (b • w)) ↔ IsPositiveFrame o (planeFrame v w) := by
  obtain ⟨c, -, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  rw [hiff, hiff, show c * cross (a • v) (b • w) = (a * b) * (c * cross v w) by
    simp [cross]; ring]
  exact mul_pos_iff_of_pos_left (mul_pos ha hb)

/-- The two vectors of a positive frame are independent. -/
theorem linearIndependent_of_isPositiveFrame
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : IsPositiveFrame o (planeFrame v w)) :
    LinearIndependent ℝ ![v, w] := by
  obtain ⟨c, -, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  exact SmoothDisc.linearIndependent_of_cross (right_ne_zero_of_mul ((hiff v w).1 h).ne')

/-- A nonzero vector is the first of some positive pair. -/
theorem exists_isPositiveFrame_second
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : ∃ m, IsPositiveFrame o (planeFrame v m) := by
  obtain ⟨c, hc, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  refine ⟨planePoint (-c * v 1) (c * v 0), (hiff _ _).2 ?_⟩
  have h0 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rw [← norm_sq_plane]; positivity
  simp only [cross, planePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [mul_pos (mul_self_pos.2 hc) h0]

/-- A linear map that carries a positive pair of vectors to a positive pair preserves
orientations. -/
theorem preservesOrientation_of_planeFrame
    {o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame o (planeFrame v w))
    (hA : IsPositiveFrame o' (planeFrame (A v) (A w))) :
    PreservesOrientation A.toLinearMap o o' := by
  have hind := linearIndependent_of_isPositiveFrame hA
  have hrange : ⊤ ≤ LinearMap.range A.toLinearMap := by
    rw [← hind.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [⟨v, rfl⟩, ⟨w, rfl⟩]
  have hsurj : Surjective A.toLinearMap := LinearMap.range_eq_top.1 (top_le_iff.1 hrange)
  refine preservesOrientation_of_isPositiveFrame
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩ h rfl ?_
  refine (congrArg (IsPositiveFrame o') (funext fun k => ?_)).mp hA
  simp only [frameMap, planeFrame, Fin.cast_eq_self]
  generalize Fin.cast finrank_euclideanSpace_fin k = m
  fin_cases m <;> rfl

/-- Maps with one value on a nonzero vector that preserve orientations form a convex set. -/
theorem convex_preservesOrientation_eq
    (o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) |
      A v = w ∧ PreservesOrientation A.toLinearMap o o'} := by
  rintro A ⟨hAv, hA⟩ B ⟨hBv, hB⟩ s t hs ht hst
  have hval : (s • A + t • B) v = w := by simp [hAv, hBv, ← add_smul, hst]
  refine ⟨hval, ?_⟩
  obtain ⟨c', hc', hiff'⟩ := exists_isPositiveFrame_planeFrame_iff o'
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second o hv
  have himg : ∀ {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}, D v = w →
      PreservesOrientation D.toLinearMap o o' → 0 < c' * cross w (D m) := fun {D} hDv hD => by
    rw [← hiff', ← hDv]
    obtain ⟨hrank, hD⟩ := hD
    refine (congrArg (IsPositiveFrame o') (funext fun k => ?_)).mp ((hD _).1 hm)
    simp only [frameMap, planeFrame, Fin.cast_eq_self]
    generalize Fin.cast finrank_euclideanSpace_fin k = i
    fin_cases i <;> rfl
  refine preservesOrientation_of_planeFrame hm ?_
  rw [hval, hiff']
  have hlin : c' * cross w ((s • A + t • B) m) =
      s * (c' * cross w (A m)) + t * (c' * cross w (B m)) := by
    simp [cross]; ring
  rw [hlin]
  have h₁ := himg hAv hA
  have h₂ := himg hBv hB
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst; subst hst; linarith
  · have := mul_nonneg ht h₂.le
    have := mul_pos hs h₁
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- Two transverse curves through a point are the axes of a chart at the point. -/
theorem exists_crossChart {c d : ℝ → M} {V : Set ℝ} (hV : IsOpen V) (h0 : (0 : ℝ) ∈ V)
    (hc : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ c V) (hd : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d V) (hcd : d 0 = c 0)
    (hind : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
      ![curveVelocity (𝓡 2) c 0, curveVelocity (𝓡 2) d 0]) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ 0 ∧
      (∀ᶠ a in 𝓝 (0 : ℝ), ψ (planePoint a 0) = c a) ∧
      ∀ᶠ b in 𝓝 (0 : ℝ), ψ (planePoint 0 b) = d b := by
  set x := c 0 with hx
  set e := extChartAt (𝓡 2) x with he
  have hcoord : ∀ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ γ V → γ 0 = x →
      ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ W ⊆ V ∧ (∀ s ∈ W, γ s ∈ e.source) ∧
        ContDiffOn ℝ ∞ (e ∘ γ) W ∧ deriv (e ∘ γ) 0 = curveVelocity (𝓡 2) γ 0 := fun γ hγ hγ0 => by
    refine ⟨V ∩ γ ⁻¹' e.source, hγ.continuousOn.isOpen_inter_preimage hV
      (isOpen_extChartAt_source x), ⟨h0, ?_⟩, inter_subset_left, fun s hs => hs.2, ?_, ?_⟩
    · show γ 0 ∈ e.source
      rw [hγ0]; exact mem_extChartAt_source x
    · refine ((contMDiffOn_extChartAt (I := 𝓡 2) (x := x)).comp (hγ.mono inter_subset_left)
        fun s hs => ?_).contDiffOn
      have := hs.2
      simpa [he] using this
    · rw [curveVelocity, ((hγ.contMDiffAt (hV.mem_nhds h0)).mdifferentiableAt (by simp)).mfderiv,
        ← fderiv_apply_one_eq_deriv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq,
        CompTriple.comp_eq, hγ0, he]
      rfl
  obtain ⟨W, hW, hW0, -, hWs, hWc, hWd⟩ := hcoord c hc rfl
  obtain ⟨Z, hZ, hZ0, -, hZs, hZc, hZd⟩ := hcoord d hd hcd
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    e (c (p 0)) + e (d (p 1)) - e x
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ W ∧ p 1 ∈ Z}
  have hU : IsOpen U := (hW.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (hZ.preimage (PiLp.continuous_apply 2 _ 1))
  have hFc : ContDiffOn ℝ ∞ F U :=
    ((hWc.comp (contDiffOn_piLp_apply 2) fun p hp => hp.1).add
      (hZc.comp (contDiffOn_piLp_apply 2) fun p hp => hp.2)).sub contDiffOn_const
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := ⟨by simpa using hW0, by simpa using hZ0⟩
  set P : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k => PiLp.proj 2 _ k
  have hF' : HasFDerivAt F ((P 0).smulRight (deriv (e ∘ c) 0) + (P 1).smulRight (deriv (e ∘ d) 0))
      0 := by
    have h₁ : HasDerivAt (e ∘ c) (deriv (e ∘ c) 0) 0 :=
      ((hWc.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hW0)).hasDerivAt
    have h₂ : HasDerivAt (e ∘ d) (deriv (e ∘ d) 0) 0 :=
      ((hZc.differentiableOn (by simp)).differentiableAt (hZ.mem_nhds hZ0)).hasDerivAt
    have hP : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)} (k : Fin 2),
        HasDerivAt γ u 0 → HasFDerivAt (fun p => γ (P k p)) ((P k).smulRight u) 0 := by
      intro γ u k h
      rw [show (0 : ℝ) = P k 0 from (map_zero _).symm] at h
      exact (h.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (P k).hasFDerivAt).congr_fderiv
        (by ext v; simp)
    exact ((hP 0 h₁).add (hP 1 h₂)).sub_const _
  have hbij : Bijective (fderiv ℝ F 0) := by
    rw [hF'.fderiv, hWd, hZd]
    set u₁ : EuclideanSpace ℝ (Fin 2) := curveVelocity (𝓡 2) c 0
    set u₂ : EuclideanSpace ℝ (Fin 2) := curveVelocity (𝓡 2) d 0
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (P 0).smulRight u₁ + (P 1).smulRight u₂
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind (v 0) (v 1)
        (by simpa [D, P] using hv)
      exact plane_ext (by simpa using h1) (by simpa using h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := D.toLinearMap).1 hinj⟩
  have hFd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F 0 :=
    isLocalDiffeomorphAt_of_bijective_mfderiv hU hFc.contMDiffOn h0U
      (by rw [mfderiv_eq_fderiv]; exact hbij)
  have hF0 : F 0 = e x := by simp [F, hx, hcd]
  have hsymm : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e.symm (F 0) :=
    ⟨{ toPartialEquiv := e.symm
       open_source := isOpen_extChartAt_target x
       open_target := isOpen_extChartAt_source x
       contMDiffOn_toFun := contMDiffOn_extChartAt_symm x
       contMDiffOn_invFun := by
        show ContMDiffOn _ _ _ e e.source
        rw [he, extChartAt_source]; exact contMDiffOn_extChartAt },
      hF0 ▸ mem_extChartAt_target x, fun _ _ => rfl⟩
  refine ⟨e.symm ∘ F, hFd.comp (K := 𝓡 2) (P := M) hsymm, ?_, ?_⟩
  · filter_upwards [hW.mem_nhds hW0] with a ha
    simp [F, planePoint, hcd, e.left_inv (hWs a ha)]
  · filter_upwards [hZ.mem_nhds hZ0] with b hb
    simp [F, planePoint, ← hx, e.left_inv (hZs b hb)]

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']
  [IsManifold (𝓡 2) ∞ M']

/-- A map of two transverse curves onto two others with the same parameters extends near their
common point. -/
theorem exists_crossExtension {c d : ℝ → M} {c' d' : ℝ → M'} {V : Set ℝ} (hV : IsOpen V)
    (h0 : (0 : ℝ) ∈ V) (hc : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ c V)
    (hd : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d V) (hc' : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ c' V)
    (hd' : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d' V) (hcd : d 0 = c 0) (hcd' : d' 0 = c' 0)
    (o : ManifoldOrientation (𝓡 2) M) (o' : ManifoldOrientation (𝓡 2) M')
    (hpos : IsPositiveFrame (o.orient (c 0))
      (planeFrame (curveVelocity (𝓡 2) c 0) (curveVelocity (𝓡 2) d 0)))
    (hpos' : IsPositiveFrame (o'.orient (c' 0))
      (planeFrame (curveVelocity (𝓡 2) c' 0) (curveVelocity (𝓡 2) d' 0))) :
    ∃ (U : Set M) (f : M → M') (δ : ℝ), IsOpen U ∧ c 0 ∈ U ∧ 0 < δ ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U ∧ (∀ y ∈ U, PreservesOrientationAt o o' f y) ∧
      ∀ a, |a| < δ → f (c a) = c' a ∧ f (d a) = d' a := by
  obtain ⟨ψ, hψ, hψc, hψd⟩ := exists_crossChart hV h0 hc hd hcd
    (linearIndependent_of_isPositiveFrame hpos)
  obtain ⟨χ, hχ, hχc, hχd⟩ := exists_crossChart hV h0 hc' hd' hcd'
    (linearIndependent_of_isPositiveFrame hpos')
  have h00 : planePoint 0 0 = 0 := discSurface.planePoint_eq_zero.2 ⟨rfl, rfl⟩
  have hψ0 : ψ 0 = c 0 := by rw [← h00]; exact hψc.self_of_nhds
  have hχ0 : χ 0 = c' 0 := by rw [← h00]; exact hχc.self_of_nhds
  set f : M → M' := χ ∘ hψ.localInverse
  have hinv : hψ.localInverse (ψ 0) = 0 := hψ.localInverse_left_inv hψ.localInverse_mem_target
  have hfd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (c 0) := by
    rw [← hψ0]
    exact hψ.localInverse_isLocalDiffeomorphAt.comp (K := 𝓡 2) (P := M') (hinv.symm ▸ hχ)
  have hf0 : f (c 0) = c' 0 := by rw [← hψ0]; simp [f, hinv, hχ0]
  have hnear : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), Continuous γ → γ 0 = 0 →
      ∀ᶠ a in 𝓝 (0 : ℝ), f (ψ (γ a)) = χ (γ a) := fun γ hγ hγ0 => by
    have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa [hγ0] using hγ.tendsto 0
    filter_upwards [ht.eventually (hψ.localInverse.open_target.mem_nhds
      hψ.localInverse_mem_target)] with a ha
    exact congrArg χ (hψ.localInverse_left_inv ha)
  have hc₀ : ∀ᶠ a in 𝓝 (0 : ℝ), f (c a) = c' a := by
    filter_upwards [hnear (fun a => planePoint a 0)
      (continuous_planePoint continuous_id continuous_const) h00, hψc, hχc]
      with a h1 h2 h3
    rw [← h2, h1, h3]
  have hd₀ : ∀ᶠ a in 𝓝 (0 : ℝ), f (d a) = d' a := by
    filter_upwards [hnear (fun a => planePoint 0 a)
      (continuous_planePoint continuous_const continuous_id) h00, hψd, hχd]
      with a h1 h2 h3
    rw [← h2, h1, h3]
  have hvel : ∀ {γ : ℝ → M} {γ' : ℝ → M'}, ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ γ V → γ 0 = c 0 →
      (∀ᶠ a in 𝓝 (0 : ℝ), f (γ a) = γ' a) →
      differential (𝓡 2) (𝓡 2) f (c 0) (curveVelocity (𝓡 2) γ 0) = curveVelocity (𝓡 2) γ' 0 :=
    fun {γ γ'} hγ hγ0 he => by
      have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ 0 :=
        (hγ.contMDiffAt (hV.mem_nhds h0)).mdifferentiableAt (by simp)
      have he' : f ∘ γ =ᶠ[𝓝 0] γ' := he
      have h1 := DFunLike.congr_fun (he'.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 2)) (1 : ℝ)
      rw [mfderiv_comp 0 (by rw [hγ0]; exact hfd.mdifferentiableAt (by simp)) hg, hγ0] at h1
      exact h1
  have hor : PreservesOrientationAt o o' f (c 0) := by
    unfold PreservesOrientationAt
    rw [hf0]
    refine preservesOrientation_of_planeFrame hpos ?_
    rw [hvel hc rfl hc₀, hvel hd hcd hd₀]
    exact hpos'
  obtain ⟨Φ, hΦ, hΦf⟩ := hfd
  set W := Φ.source
  have hfW : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f W := Φ.contMDiffOn_toFun.congr hΦf
  obtain ⟨U, hU, hUo, hcU⟩ := eventually_nhds_iff.1 ((Φ.open_source.eventually_mem hΦ).and
    (hor.eventually ((hfW.contMDiffAt (Φ.open_source.mem_nhds hΦ)).of_le (by simp))))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hc₀.and hd₀)
  exact ⟨U, f, δ, hUo, hcU, hδ, hfW.mono fun y hy => (hU y hy).1, fun y hy => (hU y hy).2,
    fun a ha => hδ' (by simpa [Real.dist_eq] using ha)⟩

omit [IsManifold (𝓡 2) ∞ M'] in
/-- The velocity of a curve after a shift of its parameter. -/
theorem curveVelocity_add_const {γ : ℝ → M'} {s : ℝ} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) :
    (curveVelocity (𝓡 2) (fun a => γ (a + s)) 0 : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡 2) γ s := by
  have h := curveVelocity_comp (I := 𝓡 2) (γ := γ) (h := fun a : ℝ => a + s) (t := 0)
    ((hγ _).mdifferentiableAt (by simp)) (by fun_prop)
  rw [deriv_add_const, deriv_id'', one_smul] at h
  exact h.trans (congrArg (fun r => (curveVelocity (𝓡 2) γ r : EuclideanSpace ℝ (Fin 2)))
    (zero_add s))

/-- Through each point there is a short curve with each given velocity. -/
theorem exists_curve_velocity (x : M) (m : EuclideanSpace ℝ (Fin 2)) :
    ∃ (V : Set ℝ) (d : ℝ → M), IsOpen V ∧ (0 : ℝ) ∈ V ∧ ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d V ∧ d 0 = x ∧
      (curveVelocity (𝓡 2) d 0 : EuclideanSpace ℝ (Fin 2)) = m := by
  set e := extChartAt (𝓡 2) x with he
  set l : ℝ → EuclideanSpace ℝ (Fin 2) := fun a => e x + a • m
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : (0 : ℝ) ∈ l ⁻¹' e.target := by simp [l, he]
  have hV := (isOpen_extChartAt_target (I := 𝓡 2) x).preimage hl.continuous
  have hd : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ (e.symm ∘ l) (l ⁻¹' e.target) :=
    (contMDiffOn_extChartAt_symm x).comp hl.contMDiff.contMDiffOn fun a ha => ha
  have hd0 : (e.symm ∘ l) 0 = x := by simp [l, he]
  refine ⟨_, e.symm ∘ l, hV, h0, hd, hd0, ?_⟩
  have hev : e ∘ (e.symm ∘ l) =ᶠ[𝓝 (0 : ℝ)] l := by
    filter_upwards [hV.mem_nhds h0] with a ha
    exact e.right_inv ha
  have hl' : fderiv ℝ l 0 1 = m := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (e x)
    rw [fderiv_apply_one_eq_deriv]
    exact h.deriv.trans (one_smul ℝ m)
  rw [curveVelocity, ((hd.contMDiffAt (hV.mem_nhds h0)).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq,
    CompTriple.comp_eq, hd0]
  rw [← he, hev.fderiv_eq]
  exact hl'

namespace SurfaceLink

variable {S S' : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- The projection of a component is smooth. -/
theorem contMDiff_shadow (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (L.shadow i) :=
  contMDiff_fst.comp (L.isFamily.smooth i)

/-- A map of the shadow of a regular projection given branch by branch, one to one and keeping
the senses of the crossings, extends to an orientation-preserving embedding of a neighbourhood
of the shadow. -/
theorem exists_extension_near_shadow (hn : Nonempty (Fin L.numComponents)) (hL : L.IsGeneric)
    {γ : Fin L.numComponents → ℝ → S'.carrier} (hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (γ i))
    (hne : ∀ i t, (curveVelocity (𝓡 2) (γ i) t : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hmatch : ∀ i j t u, L.shadow i t = L.shadow j u ↔ γ i t = γ j u)
    (hsign : ∀ i j t u, L.shadow i t = L.shadow j u →
      IsPositiveFrame (S.orientation.orient (L.shadow i t))
        (planeFrame (L.shadowVelocity i t) (L.shadowVelocity j u)) →
      IsPositiveFrame (S'.orientation.orient (γ i t))
        (planeFrame (curveVelocity (𝓡 2) (γ i) t) (curveVelocity (𝓡 2) (γ j) u))) :
    ∃ (O : Set S.carrier) (Φ : S.carrier → S'.carrier), IsOpen O ∧ L.shadowImage ⊆ O ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ Φ O ∧ InjOn Φ O ∧
      (∀ x ∈ O, PreservesOrientationAt S.orientation S'.orientation Φ x) ∧
      ∀ i t, Φ (L.shadow i t) = γ i t := by
  classical
  obtain ⟨i₀⟩ := hn
  set v := L.shadowVelocity with hvdef
  set w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i t => curveVelocity (𝓡 2) (γ i) t with hwdef
  let g : S.carrier → S'.carrier := fun y =>
    if h : ∃ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = y then γ h.choose.1 h.choose.2
    else γ i₀ 0
  have hg : ∀ i t, g (L.shadow i t) = γ i t := fun i t => by
    have h : ∃ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow i t := ⟨(i, t), rfl⟩
    simp only [g, dif_pos h]
    exact (hmatch _ _ _ _).1 h.choose_spec
  let P : S.carrier → Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun y =>
    {A | (∀ i t, L.shadow i t = y → A (v i t) = w i t) ∧
      PreservesOrientation A.toLinearMap (S.orientation.orient y) (S'.orientation.orient (g y))}
  have hP : ∀ y ∈ L.shadowImage, Convex ℝ (P y) := by
    rintro y hy A hA B hB s t hs ht hst
    obtain ⟨i, u, rfl⟩ : ∃ i u, L.shadow i u = y := by simpa [shadowImage] using hy
    refine ⟨fun j r hjr => ?_, (convex_preservesOrientation_eq _ _ (hL.immersed i u) _
      ⟨hA.1 i u rfl, hA.2⟩ ⟨hB.1 i u rfl, hB.2⟩ hs ht hst).2⟩
    simp [hA.1 j r hjr, hB.1 j r hjr, ← add_smul, hst]
  have hSper : ∀ i, Periodic (L.shadow i) 1 := fun i t =>
    congrArg Prod.fst (L.isFamily.periodic i t)
  have hgper : ∀ i t (k : ℤ), γ i (t + k) = γ i t := fun i t k =>
    (hmatch i i (t + k) t).1 (L.shadow_add_int i t k)
  -- near each point of the shadow the map extends
  have hloc : ∀ y ∈ L.shadowImage, ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ f : S.carrier → S'.carrier,
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U ∧
      ∀ z ∈ L.shadowImage ∩ U, f z = g z ∧ differential (𝓡 2) (𝓡 2) f z ∈ P z := by
    intro y hy
    obtain ⟨i, t, rfl⟩ : ∃ i t, L.shadow i t = y := by simpa [shadowImage] using hy
    suffices ∃ (U : Set S.carrier) (f : S.carrier → S'.carrier) (δ : ℝ)
        (T : Set (Fin L.numComponents × ℝ)), IsOpen U ∧ L.shadow i t ∈ U ∧ 0 < δ ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U ∧
        (∀ z ∈ U, PreservesOrientationAt S.orientation S'.orientation f z) ∧
        (∀ j u, L.shadow j u = L.shadow i t → ∃ r ∈ T, r.1 = j ∧ ∃ k : ℤ, u = r.2 + k) ∧
        ∀ r ∈ T, ∀ a, |a| < δ → f (L.shadow r.1 (a + r.2)) = γ r.1 (a + r.2) by
      obtain ⟨U, f, δ, T, hU, hyU, hδ, hf, hfo, hT, hfT⟩ := this
      obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (eventually_exists_near
        (g := L.shadow) (A := univ) (S := T) (fun j => (L.contMDiff_shadow j).continuous) hSper
        isClosed_univ (fun _ _ _ => mem_univ _) (y₀ := L.shadow i t)
        (fun p _ hp => by
          obtain ⟨r, hr, h1, k, hk⟩ := hT p.1 p.2 hp
          exact ⟨r, hr, h1, k, hk⟩) hδ)
      have hval : ∀ j u, L.shadow j u ∈ W → f (L.shadow j u) = γ j u := fun j u hu => by
        obtain ⟨r, hr, hrj, k, hk⟩ := hW _ hu (j, u) (mem_univ _) rfl
        obtain rfl : r.1 = j := hrj
        have := hfT r hr _ hk
        rw [sub_add_cancel, L.shadow_add_int, hgper] at this
        exact this
      refine ⟨U ∩ W, hU.inter hWo, ⟨hyU, hyW⟩, f, hf.mono inter_subset_left, ?_⟩
      rintro z ⟨hzK, hzU, hzW⟩
      have hfz : f z = g z := by
        obtain ⟨j, u, rfl⟩ : ∃ j u, L.shadow j u = z := by simpa [shadowImage] using hzK
        rw [hval j u hzW, hg]
      refine ⟨hfz, fun j u hju => ?_, hfz ▸ hfo z hzU⟩
      subst hju
      have hev : f ∘ L.shadow j =ᶠ[𝓝 u] γ j := by
        filter_upwards [(L.contMDiff_shadow j).continuous.continuousAt.preimage_mem_nhds
          (hWo.mem_nhds hzW)] with a ha
        exact hval j a ha
      have h1 := DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 2)) (1 : ℝ)
      rw [mfderiv_comp u ((hf.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp))
        ((L.contMDiff_shadow j u).mdifferentiableAt (by simp))] at h1
      exact h1
    have hshift : ∀ (T : ℝ), ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun a : ℝ => a + T := fun T =>
      (contDiff_id.add contDiff_const).contMDiff
    have hS := fun j u => ((L.contMDiff_shadow j).comp (hshift u)).contMDiffOn (s := univ)
    have hS' := fun j u => ((hγ j).comp (hshift u)).contMDiffOn (s := univ)
    obtain ⟨p, hp, hpy⟩ : ∃ p : Fin L.numComponents × ℝ,
        p.2 ∈ Ico (0 : ℝ) 1 ∧ L.shadow p.1 p.2 = L.shadow i t :=
      ⟨(i, Int.fract t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by
        show L.shadow i (t - ⌊t⌋) = L.shadow i t
        rw [sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]⟩
    have hrep : ∀ j u, L.shadow j u = L.shadow i t → ∀ T : Set (Fin L.numComponents × ℝ),
        (∀ q : Fin L.numComponents × ℝ, q.2 ∈ Ico (0 : ℝ) 1 →
          L.shadow q.1 q.2 = L.shadow i t → q ∈ T) →
        ∃ r ∈ T, r.1 = j ∧ ∃ k : ℤ, u = r.2 + k := fun j u h T hT =>
      ⟨(j, Int.fract u), hT _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (by
        show L.shadow j (u - ⌊u⌋) = _
        rw [sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]; exact h), rfl, ⌊u⌋,
        (Int.fract_add_floor u).symm⟩
    by_cases hq : ∃ q : Fin L.numComponents × ℝ,
        q.2 ∈ Ico (0 : ℝ) 1 ∧ q ≠ p ∧ L.shadow q.1 q.2 = L.shadow i t
    · obtain ⟨q, hq, hqp, hqy⟩ := hq
      obtain ⟨a, b, hab, hay, hby, hpos⟩ : ∃ a b : Fin L.numComponents × ℝ,
          ({a, b} : Set _) = {p, q} ∧ L.shadow a.1 a.2 = L.shadow i t ∧
          L.shadow b.1 b.2 = L.shadow i t ∧
          IsPositiveFrame (S.orientation.orient (L.shadow i t))
            (planeFrame (v a.1 a.2) (v b.1 b.2)) := by
        rcases isPositiveFrame_or_swap (S.orientation.orient (L.shadow i t))
          (hL.transverse p q hp hq hqp.symm (hpy.trans hqy.symm)) with h | h
        exacts [⟨p, q, rfl, hpy, hqy, h⟩, ⟨q, p, pair_comm q p, hqy, hpy, h⟩]
      have hpos' := hsign a.1 b.1 a.2 b.2 (hay.trans hby.symm) (by rwa [hay])
      obtain ⟨U, f, δ, hU, hyU, hδ, hf, hfo, hfab⟩ := exists_crossExtension isOpen_univ
        (mem_univ 0) (hS a.1 a.2) (hS b.1 b.2) (hS' a.1 a.2) (hS' b.1 b.2)
        (by simp [hay, hby]) (by simpa using ((hmatch _ _ _ _).1 (hby.trans hay.symm)))
        S.orientation S'.orientation
        (by
          show IsPositiveFrame _ (planeFrame
            (curveVelocity (𝓡 2) (fun r => L.shadow a.1 (r + a.2)) 0)
            (curveVelocity (𝓡 2) (fun r => L.shadow b.1 (r + b.2)) 0))
          rw [curveVelocity_add_const (L.contMDiff_shadow _),
            curveVelocity_add_const (L.contMDiff_shadow _)]
          simp only [comp_apply, zero_add, hay]
          exact hpos)
        (by
          show IsPositiveFrame _ (planeFrame
            (curveVelocity (𝓡 2) (fun r => γ a.1 (r + a.2)) 0)
            (curveVelocity (𝓡 2) (fun r => γ b.1 (r + b.2)) 0))
          rw [curveVelocity_add_const (hγ _), curveVelocity_add_const (hγ _)]
          simpa using hpos')
      refine ⟨U, f, δ, {p, q}, hU, by simpa [hay] using hyU, hδ, hf, hfo,
        fun j u h => hrep j u h _ fun r hr hry => ?_, ?_⟩
      · rcases hL.double p q r hp hq hr (hpy.trans hqy.symm) (hpy.trans hry.symm) with h | h | h
        exacts [absurd h.symm hqp, .inl h.symm, .inr h.symm]
      · intro r hr c hc
        rw [← hab] at hr
        rcases hr with rfl | rfl
        exacts [(hfab c hc).1, (hfab c hc).2]
    · push Not at hq
      obtain ⟨m, hm⟩ : ∃ m, IsPositiveFrame (S.orientation.orient (L.shadow i t))
          (planeFrame (v p.1 p.2) m) := by
        exact exists_isPositiveFrame_second _ (hL.immersed p.1 p.2)
      obtain ⟨m', hm'⟩ : ∃ m', IsPositiveFrame (S'.orientation.orient (γ p.1 p.2))
          (planeFrame (w p.1 p.2) m') := exists_isPositiveFrame_second _ (hne p.1 p.2)
      obtain ⟨V, d, hV, hV0, hd, hd0, hdm⟩ := exists_curve_velocity (L.shadow i t) m
      obtain ⟨V', d', hV', hV0', hd', hd0', hdm'⟩ := exists_curve_velocity (γ p.1 p.2) m'
      obtain ⟨U, f, δ, hU, hyU, hδ, hf, hfo, hfab⟩ := exists_crossExtension (hV.inter hV')
        (⟨hV0, hV0'⟩ : (0 : ℝ) ∈ V ∩ V') ((hS p.1 p.2).mono (subset_univ _))
        (hd.mono inter_subset_left) ((hS' p.1 p.2).mono (subset_univ _))
        (hd'.mono inter_subset_right) (by simp [hd0, hpy]) (by simp [hd0'])
        S.orientation S'.orientation
        (by
          show IsPositiveFrame _ (planeFrame
            (curveVelocity (𝓡 2) (fun r => L.shadow p.1 (r + p.2)) 0) (curveVelocity (𝓡 2) d 0))
          rw [curveVelocity_add_const (L.contMDiff_shadow _), hdm]
          simp only [comp_apply, zero_add, hpy]
          exact hm)
        (by
          show IsPositiveFrame _ (planeFrame
            (curveVelocity (𝓡 2) (fun r => γ p.1 (r + p.2)) 0) (curveVelocity (𝓡 2) d' 0))
          rw [curveVelocity_add_const (hγ _), hdm']
          simpa using hm')
      refine ⟨U, f, δ, {p}, hU, by simpa [hpy] using hyU, hδ, hf, hfo,
        fun j u h => hrep j u h _ fun r hr hry => by_contra fun hne' => hq r hr hne' hry, ?_⟩
      rintro r rfl c hc
      exact (hfab c hc).1
  obtain ⟨O, hO, hKO, Φ, hΦ, hΦg⟩ := exists_contMDiffOn_extension_of_local
    L.isCompact_shadowImage g P hP hloc
  have hmem : ∀ i t, L.shadow i t ∈ L.shadowImage := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hval : ∀ i t, Φ (L.shadow i t) = γ i t := fun i t =>
    ((hΦg _ (hmem i t)).1).trans (hg i t)
  obtain ⟨W, hW, hKW, hWO, hWinj, hWor⟩ := exists_isOpen_injOn_preservesOrientationAt
    (o := S.orientation) (o' := S'.orientation) L.isCompact_shadowImage hO hKO
    (hΦ.of_le (by simp))
    (fun y hy z hz h => by
      obtain ⟨i, t, rfl⟩ : ∃ i t, L.shadow i t = y := by simpa [shadowImage] using hy
      obtain ⟨j, u, rfl⟩ : ∃ j u, L.shadow j u = z := by simpa [shadowImage] using hz
      rw [hval, hval] at h
      exact (hmatch _ _ _ _).2 h)
    (fun y hy => by
      unfold PreservesOrientationAt
      rw [(hΦg y hy).1]
      exact (hΦg y hy).2.2)
  exact ⟨W, Φ, hW, hKW, hΦ.mono hWO, hWinj, hWor, hval⟩

end SurfaceLink

end Canon

end
