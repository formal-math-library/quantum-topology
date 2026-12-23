import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.EdgeSlamDunk
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Domain
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.EllipseLeafTube
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.ModelCurve
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# A Y-graph with two crossings switched is trivial

When the first ellipse of the standard Y-graph link is lifted past the next one, the disc of the
next ellipse meets only its leaf, once; with that pair gone so does the disc of the last ellipse;
with that pair gone too, the graph of the lift over the disc of the first ellipse meets only its
leaf. Three slam-dunks in this order give space back by a map with compact support in the
handlebody, which every Y-graph carries into its manifold.

## Main definitions

* `Canon.YGraphModel.offComponent`: the six curves with the first ellipse lifted.

## Main results

* `Canon.YGraphModel.exists_offState`: surgery on them gives space back inside the handlebody;
* `Canon.IsYGraphFamily.exists_gluing`: such surgeries are carried by disjoint Y-graphs.
-/

noncomputable section

open Set Topology Function Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.YGraphModel

open UnknotTube (V)
open SlamDunk (pairTube)

/-- The six curves of the standard Y-graph link with the first ellipse lifted. -/
def offComponent (c : Bool × Fin 3) : Set V :=
  if c = (false, 0) then range (liftedEllipse 1) else yGraphComponent c

/-! ### Framings from planes -/

/-- An oriented tube whose core and longitude lie in one coordinate plane is Seifert framed: the
longitude bounds on one side of the plane. -/
theorem isSeifertFramedTube_of_plane {K : Set V} {τ : Circle × ℂ → V}
    (hτ : IsOrientedTube (standardOrientation 3) K τ) (i : Fin 3) (hK : ∀ p ∈ K, p i = 0)
    (hl : ∀ z : Circle, τ (z, 1) i = 0) :
    IsSeifertFramedTube (standardOrientation 3) K τ := by
  refine ⟨hτ, ?_⟩
  set e : V := EuclideanSpace.single i 1
  have he : e i = 1 := by simp [e]
  set D : Set V := {p | 0 < p i ∨ p ∈ range fun z : Circle => τ (z, 1)}
  have hstar : StarConvex ℝ e D := fun p hp a b ha hb hab => by
    have hcoord : (a • e + b • p) i = a + b * p i := by simp [he]
    rcases hp with hp | ⟨z, rfl⟩
    · refine .inl (hcoord ▸ ?_)
      rcases ha.eq_or_lt with rfl | ha
      · rw [show b = 1 by linarith]; linarith
      · have := mul_nonneg hb hp.le; linarith
    · rcases ha.eq_or_lt with rfl | ha
      · exact .inr ⟨z, by simp [show b = 1 by linarith]⟩
      · exact .inl (by rw [hcoord, hl z]; linarith)
  have := hstar.contractibleSpace ⟨e, .inl (he ▸ one_pos)⟩
  have hDK : ∀ p ∈ D, p ∉ K := by
    rintro p (hp | ⟨z, rfl⟩) hm
    · exact hp.ne' (hK p hm)
    · exact hτ.notMem one_ne_zero hm
  let γ : C(Circle, ↥D) := ⟨fun z => ⟨τ (z, 1), .inr ⟨z, rfl⟩⟩,
    (hτ.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let f : C(↥D, ↥Kᶜ) := ⟨fun p => ⟨p.1, hDK p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact isNullHomologousCurve_of_factor γ f

/-- A positive diffeomorphism of space keeps Seifert framings. -/
theorem isSeifertFramedTube_comp {K : Set V} {τ : Circle × ℂ → V}
    (h : IsSeifertFramedTube (standardOrientation 3) K τ) (D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V)
    (hD : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) D) :
    IsSeifertFramedTube (standardOrientation 3) (D '' K) (D ∘ τ) := by
  obtain ⟨hτ, hl⟩ := h
  have hc : coreCircle (D ∘ τ) = D '' K := by
    rw [← hτ.range_core, coreCircle, ← range_comp]
    rfl
  refine ⟨hc ▸ hτ.comp_of_subset (subset_univ _) D.injective.injOn
    (fun p _ => D.isLocalDiffeomorph p) (fun p _ => hD p), ?_⟩
  let g : C(↥Kᶜ, ↥(D '' K)ᶜ) :=
    ⟨fun x => ⟨D x, fun hx => x.2 (D.injective.mem_set_image.1 hx)⟩,
      (D.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-! ### The slam-dunk at a placed ellipse and leaf -/

/-- The slam-dunk at the image of the first ellipse and leaf under a positive diffeomorphism of
space, inside an open set about the images of the leaf and of the disc of the ellipse, with the
tubes inside a given open set. -/
theorem exists_leafSlam (D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V)
    (hD : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) D)
    {O W : Set V} (hO : IsOpen O) (hW : IsOpen W)
    (hA : ∀ p ∈ yGraphComponent (true, 0), D p ∈ O)
    (hB : ∀ p : V, p 0 ^ 2 / 4 + p 1 ^ 2 ≤ 1 → p 2 = 0 → D p ∈ O)
    (hWc : ∀ b, D '' yGraphComponent (b, 0) ⊆ W) :
    ∃ (τ σ : Bool → Circle × ℂ → V) (ψ : V → V) (K : Set V),
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ ψ ∧
      IsCompact K ∧ K ⊆ O ∧ (∀ p ∉ K, ψ p = p) ∧
      ∀ b, range (τ b) ⊆ K ∩ W ∧
        IsSeifertFramedTube (standardOrientation 3) (D '' yGraphComponent (!b, 0)) (τ b) := by
  obtain ⟨Φ, hΦ, hΦO, hre, hone, hcirc⟩ :=
    exists_ellipseLeafTube (hO.preimage D.continuous) hA hB
  have hT := hΦ.comp_of_subset (o₁ := standardOrientation 3) (ψ := D) (subset_univ _)
    D.injective.injOn (fun p _ => D.isLocalDiffeomorph p) fun p _ => hD p
  obtain ⟨g, R, hR, hg, -, hfar, -⟩ := SlamDunk.exists_discShift
  obtain ⟨ψ, hψ, -, hfix⟩ := SlamDunk.exists_isFramedSurgeryGluing_shiftMap hT hR hg hfar
  obtain ⟨hzero, hreal, hmer, hnorm⟩ := SlamDunk.pairTube_props
  have hcore : ∀ b, range (fun z : Circle => Φ (pairTube b (z, 0))) =
      yGraphComponent (!b, 0) := by
    rintro (_ | _)
    · simpa only [(hzero _).1, Bool.not_false] using hΦ.range_core
    · simpa only [(hzero _).2, Bool.not_true] using hcirc
  have hcore' : ∀ b, coreCircle ((D ∘ Φ) ∘ pairTube b) = D '' yGraphComponent (!b, 0) := fun b => by
    rw [← hcore b, ← range_comp]; rfl
  obtain ⟨τ, σ, hτ, hrange, hτc, hline⟩ := hψ.exists_thin (W := fun _ => W) (fun _ => hW)
    fun b => (hcore' b).trans_subset (hWc (!b))
  refine ⟨τ, σ, ψ, (D ∘ Φ) '' {q | ‖q.2‖ ≤ R}, hτ, ?_, ?_, hfix, fun b => ⟨?_, ?_⟩⟩
  · have : {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R := by
      ext q; simp
    exact (this ▸ isCompact_univ.prod (isCompact_closedBall _ _)).image
      hT.isOpenEmbedding.continuous
  · rintro _ ⟨q, -, rfl⟩
    exact hΦO (mem_range_self q)
  · rintro _ ⟨q, rfl⟩
    obtain ⟨hw, q', hq'⟩ := hrange b (mem_range_self q)
    exact ⟨⟨pairTube b q', (hnorm b q').trans hR, hq'⟩, hw⟩
  · -- pulled back, the real annulus lies in the plane of the curve
    have hτ₀ := (hτ.link.tube b).comp_of_subset (o₁ := standardOrientation 3) (ψ := D.symm)
      (subset_univ _) D.symm.injective.injOn (fun p _ => D.symm.isLocalDiffeomorph p)
      fun p _ => by
        have h := PreservesOrientationAt.of_comp_right (f := D) (g := D.symm)
          (o := standardOrientation 3) (o' := standardOrientation 3) (o'' := standardOrientation 3)
          (hD (D.symm p))
          ((preservesOrientationAt_id _).congr
            (Filter.Eventually.of_forall fun q => D.symm_apply_apply q))
          (D.symm.contMDiff.mdifferentiable (by simp) _)
          (D.contMDiff.mdifferentiable (by simp) _)
        rwa [D.apply_symm_apply] at h
    have hK₀ : coreCircle (D.symm ∘ τ b) = yGraphComponent (!b, 0) := by
      have : coreCircle (D.symm ∘ τ b) = D.symm '' coreCircle (τ b) :=
        range_comp D.symm fun z : Circle => τ b (z, 0)
      rw [this, hτc b, hcore' b, ← image_comp]
      simp
    rw [hK₀] at hτ₀
    have h : IsSeifertFramedTube (standardOrientation 3) (yGraphComponent (!b, 0))
        (D.symm ∘ τ b) := by
      refine isSeifertFramedTube_of_plane hτ₀ (bif b then 2 else 1) (fun p hp => ?_) fun z => ?_
      · cases b
        · exact hp.2
        · exact hp.2
      · obtain ⟨s, hs⟩ := hline b z 1
        simp only [Complex.ofReal_one, comp_apply] at hs
        rw [comp_apply, hs, D.symm_apply_apply]
        cases b
        · obtain ⟨s', hs'⟩ := hreal z s
          rw [hs']; exact hre z s'
        · rw [← Prod.mk.eta (p := pairTube true (z, (s : ℂ))), hmer z s]
          exact hone _
    have h' := isSeifertFramedTube_comp h D hD
    rwa [show ⇑D ∘ ⇑D.symm ∘ τ b = τ b from funext fun q => D.apply_symm_apply _] at h'

/-! ### The placements -/

/-- The cyclic turn of the coordinates that carries the first ellipse and leaf to the `j`-th. -/
def rotate (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 fun i => p (i - j)
      invFun := fun p => WithLp.toLp 2 fun i => p (i + j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by ext i; simp
      right_inv := fun p => by ext i; simp }

theorem rotate_apply (j : Fin 3) (p : V) (i : Fin 3) : rotate j p i = p (i - j) := rfl

theorem isOrientationPreserving_rotate (j : Fin 3) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (rotate j).toDiffeomorph := fun p => by
  refine Clasper.preservesOrientationAt_affine (rotate j : V →L[ℝ] V).hasFDerivAt ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases j <;> simp [rotate, LinearMap.toMatrix_apply,
    show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
    show (1 : Fin 3) - 2 = 2 from rfl]

theorem rotate_image (j : Fin 3) (b : Bool) :
    (rotate j).toDiffeomorph '' yGraphComponent (b, 0) = yGraphComponent (b, j) := by
  ext p
  show p ∈ (rotate j).toEquiv '' _ ↔ _
  rw [Equiv.image_eq_preimage_symm, mem_preimage]
  cases b <;> fin_cases j <;> simp [yGraphComponent, rotate]

/-- Space sheared by the profile of the lift. -/
def liftShear : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun p := !₂[p 0, p 1, p 2 + profile (p 0 / 2)]
  invFun p := !₂[p 0, p 1, p 2 - profile (p 0 / 2)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : V => p i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    fin_cases i <;> simp
    exacts [hc 0, hc 1, (hc 2).add (contDiff_profile.comp ((hc 0).div_const 2))]
  contMDiff_invFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : V => p i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    fin_cases i <;> simp
    exacts [hc 0, hc 1, (hc 2).sub (contDiff_profile.comp ((hc 0).div_const 2))]

theorem liftShear_apply (p : V) : liftShear p = !₂[p 0, p 1, p 2 + profile (p 0 / 2)] := rfl

theorem isOrientationPreserving_liftShear :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) liftShear := fun p => by
  let d : ℝ := deriv (fun x => profile (x / 2)) (p 0)
  let L : V →ₗ[ℝ] V :=
    { toFun := fun v => !₂[v 0, v 1, v 2 + d * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring }
  refine Clasper.preservesOrientationAt_affine (L := LinearMap.toContinuousLinearMap L) ?_ ?_
  · have hc : ∀ i : Fin 3, HasFDerivAt (fun q : V => q i) (UnknotTube.coord i) p := fun i =>
      (UnknotTube.coord i).hasFDerivAt
    have hb : HasDerivAt (fun x => profile (x / 2)) d (p 0) :=
      ((contDiff_profile.comp (contDiff_id.div_const 2)).differentiable (by simp) _).hasDerivAt
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hc 0).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun q => by simp [liftShear_apply])
      ext v; simp [L]
    · refine ((hc 1).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun q => by simp [liftShear_apply])
      ext v; simp [L]
    · refine (((hc 2).add (hb.comp_hasFDerivAt p (hc 0))).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun q => by simp [liftShear_apply])
      ext v; simp [L]
  · show 0 < LinearMap.det L
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]

theorem liftShear_image_ellipse :
    liftShear '' yGraphComponent (false, 0) = range (liftedEllipse 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨h₁, h₂⟩, rfl⟩
    simp at h₁ h₂
    set z : ℂ := ⟨p 0 / 2, p 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, sqrt_eq_one]
      show p 0 / 2 * (p 0 / 2) + p 1 * p 1 = 1
      linarith
    have hc : cos z.arg = p 0 / 2 := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)), hn, div_one]
    have hs : sin z.arg = p 1 := by rw [Complex.sin_arg, hn, div_one]
    refine ⟨z.arg / (2 * π), ?_⟩
    have e : 2 * π * (z.arg / (2 * π)) = z.arg := by field_simp
    simp only [liftedEllipse, e, hc, hs, one_mul]
    ext i
    fin_cases i <;> simp [liftShear_apply, h₂]
    ring
  · rintro _ ⟨t, rfl⟩
    refine ⟨!₂[2 * cos (2 * π * t), sin (2 * π * t), 0], ⟨?_, by simp⟩, ?_⟩
    · simp
      linarith [sin_sq_add_cos_sq (2 * π * t)]
    · ext i
      fin_cases i <;> simp [liftShear_apply, liftedEllipse]

theorem profile_leaf {p : V} (hp : p ∈ yGraphComponent (true, 0)) : profile (p 0 / 2) = 0 := by
  obtain ⟨h₁, -⟩ := hp
  simp at h₁
  refine profile_eq_zero (le_trans ?_ (le_abs_self _))
  nlinarith [sq_nonneg (p 2), sq_nonneg (p 0 - 2 + 1 / 2)]

theorem liftShear_image_leaf :
    liftShear '' yGraphComponent (true, 0) = yGraphComponent (true, 0) := by
  have h : ∀ p ∈ yGraphComponent (true, 0), liftShear p = p := fun p hp => by
    ext i
    fin_cases i <;> simp [liftShear_apply, profile_leaf hp]
  rw [image_congr h, image_id']

/-! ### The three slam-dunks -/

theorem isClosed_yGraphComponent (c : Bool × Fin 3) : IsClosed (yGraphComponent c) := by
  obtain ⟨b, j⟩ := c
  have hc : ∀ i : Fin 3, Continuous fun p : V => p i := fun i => PiLp.continuous_apply 2 _ i
  cases b <;> exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (hc _) continuous_const)

theorem isClosed_offComponent (c : Bool × Fin 3) : IsClosed (offComponent c) := by
  rw [offComponent]
  split_ifs
  · rw [← liftShear_image_ellipse]
    exact liftShear.toHomeomorph.isClosedMap _ (isClosed_yGraphComponent _)
  · exact isClosed_yGraphComponent c

/-- The leaves lie in the handlebody, and apart from its own curves each leaf misses those of the
lifted link. -/
theorem leaf_avoid {j : Fin 3} {p : V} (hp : p ∈ yGraphComponent (true, j)) :
    p ∈ yGraphDomain ∧ p ∉ range (liftedEllipse 1) ∧
      ∀ c : Bool × Fin 3, c ≠ (true, j) → c ≠ (false, 0) → p ∉ yGraphComponent c := by
  obtain ⟨h₁, h₂⟩ := id hp
  refine ⟨fun i ⟨h₃, h₄⟩ => ?_, ?_, fun c hc₁ hc₂ hm => ?_⟩
  · fin_cases j <;> fin_cases i <;> simp at h₁ h₂ h₃ h₄ <;> simp [h₄, h₃] at h₁ ⊢ <;>
      nlinarith
  · rintro ⟨t, rfl⟩
    obtain ⟨h, -, -⟩ := liftedEllipse_notMem (h := 1) ⟨zero_le_one, le_rfl⟩ t
      (c := (true, j)) (by simp) hp
    simp at h
  · obtain ⟨b, i⟩ := c
    cases b <;> obtain ⟨h₃, h₄⟩ := hm <;> fin_cases j <;> fin_cases i <;>
      simp at hc₁ hc₂ h₁ h₂ h₃ h₄ <;>
      (try simp [h₂, h₄] at h₁ h₃) <;> nlinarith

/-- A point of the disc of a later ellipse lies in the handlebody, off the lifted ellipse and off
the leaves of the other ellipses; the disc of the second ellipse misses the third. -/
theorem disc_avoid {j : Fin 3} (hj : j ≠ 0) {p : V}
    (h₁ : p j ^ 2 / 4 + p (j + 1) ^ 2 ≤ 1) (h₂ : p (j + 2) = 0) :
    p ∈ yGraphDomain ∧ p ∉ range (liftedEllipse 1) ∧
      (∀ i, i ≠ j → p ∉ yGraphComponent (true, i)) ∧
      (j = 1 → p ∉ yGraphComponent (false, 2)) := by
  refine ⟨fun i ⟨h₃, h₄⟩ => ?_, ?_, fun i hi ⟨h₃, h₄⟩ => ?_, ?_⟩
  · fin_cases j <;> fin_cases i <;> simp at hj h₁ h₂ h₃ h₄ <;>
      simp [h₃, h₄] at h₁ ⊢ <;> nlinarith
  · rintro ⟨t, rfl⟩
    have hsc := sin_sq_add_cos_sq (2 * π * t)
    have hp := profile_mem (cos (2 * π * t))
    fin_cases j <;> simp [liftedEllipse] at hj h₁ h₂
    · rw [h₂] at hsc h₁
      rw [profile_zero] at h₁
      nlinarith
    · rw [h₂] at hsc
      nlinarith [sq_nonneg (profile (cos (2 * π * t)))]
  · fin_cases j <;> fin_cases i <;> simp at hj hi h₁ h₂ h₃ h₄ <;>
      (try simp only [h₂, h₄] at h₁ h₃) <;> nlinarith
  · rintro rfl ⟨h₃, h₄⟩
    simp at h₁ h₂ h₃ h₄
    simp only [h₂, h₄] at h₁ h₃
    nlinarith

/-- Surgery on the six curves with the first ellipse lifted gives space back by a map which is
the identity off a compact part of the handlebody. -/
theorem exists_offState :
    ∃ (θ σ : Bool × Fin 3 → Circle × ℂ → V) (ψ : V → V) (K : Set V),
      (∀ c, IsSeifertFramedTube (standardOrientation 3) (offComponent c) (θ c) ∧
        range (θ c) ⊆ K) ∧
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) θ σ ψ ∧
      IsCompact K ∧ K ⊆ yGraphDomain ∧ ∀ p ∉ K, ψ p = p := by
  have hoff : ∀ c, c ≠ (false, 0) → offComponent c = yGraphComponent c := fun c hc => if_neg hc
  have hoff0 : offComponent (false, 0) = range (liftedEllipse 1) := if_pos rfl
  -- the later ellipses miss the lifted one
  have helli : ∀ i : Fin 3, i ≠ 0 → ∀ p ∈ yGraphComponent (false, i),
      p ∈ yGraphDomain ∧ p ∉ range (liftedEllipse 1) ∧
        (∀ k, k ≠ i → p ∉ yGraphComponent (true, k)) ∧
        (i = 1 → p ∉ yGraphComponent (false, 2)) := fun i hi p hp =>
    disc_avoid hi hp.1.le hp.2
  -- the first slam-dunk
  set A₁ : Set V := offComponent (false, 0) ∪ offComponent (false, 2) ∪ offComponent (true, 0) ∪
    offComponent (true, 2)
  have hA₁ : IsClosed A₁ := ((((isClosed_offComponent _).union (isClosed_offComponent _)).union
    (isClosed_offComponent _)).union (isClosed_offComponent _))
  obtain ⟨τ₁, σ₁, ψ₁, K₁, g₁, hK₁, hK₁O, hfix₁, hτ₁⟩ :=
    exists_leafSlam (rotate 1).toDiffeomorph (isOrientationPreserving_rotate 1)
      (O := yGraphDomain ∩ A₁ᶜ) (W := univ) (isOpen_yGraphDomain.inter hA₁.isOpen_compl) isOpen_univ
      (fun p hp => by
        have hq : (rotate 1).toDiffeomorph p ∈ yGraphComponent (true, 1) :=
          rotate_image 1 true ▸ mem_image_of_mem _ hp
        obtain ⟨hd, h0, hc⟩ := leaf_avoid hq
        refine ⟨hd, ?_⟩
        simp only [A₁, mem_compl_iff, mem_union, hoff0, hoff (false, 2) (by simp),
          hoff (true, 0) (by simp), hoff (true, 2) (by simp), not_or]
        exact ⟨⟨⟨h0, hc _ (by simp) (by simp)⟩, hc _ (by simp) (by simp)⟩,
          hc _ (by simp) (by simp)⟩)
      (fun p h₁ h₂ => by
        obtain ⟨hd, h0, hl, he⟩ := disc_avoid (j := 1) (by simp) (p := (rotate 1).toDiffeomorph p)
          (by show rotate 1 p 1 ^ 2 / 4 + rotate 1 p (1 + 1) ^ 2 ≤ 1
              simpa [rotate_apply] using h₁)
          (by show rotate 1 p (1 + 2) = 0
              simpa [rotate_apply] using h₂)
        refine ⟨hd, ?_⟩
        simp only [A₁, mem_compl_iff, mem_union, hoff0, hoff (false, 2) (by simp),
          hoff (true, 0) (by simp), hoff (true, 2) (by simp), not_or]
        exact ⟨⟨⟨h0, he rfl⟩, hl 0 (by decide)⟩, hl 2 (by decide)⟩)
      fun b => subset_univ _
  -- the second
  set A₂ : Set V := offComponent (false, 0) ∪ offComponent (true, 0)
  have hA₂ : IsClosed A₂ := (isClosed_offComponent _).union (isClosed_offComponent _)
  obtain ⟨τ₂, σ₂, ψ₂, K₂, g₂, hK₂, hK₂O, hfix₂, hτ₂⟩ :=
    exists_leafSlam (rotate 2).toDiffeomorph (isOrientationPreserving_rotate 2)
      (O := yGraphDomain ∩ A₂ᶜ) (W := K₁ᶜ) (isOpen_yGraphDomain.inter hA₂.isOpen_compl)
      hK₁.isClosed.isOpen_compl
      (fun p hp => by
        have hq : (rotate 2).toDiffeomorph p ∈ yGraphComponent (true, 2) :=
          rotate_image 2 true ▸ mem_image_of_mem _ hp
        obtain ⟨hd, h0, hc⟩ := leaf_avoid hq
        refine ⟨hd, ?_⟩
        simp only [A₂, mem_compl_iff, mem_union, hoff0, hoff (true, 0) (by simp), not_or]
        exact ⟨h0, hc _ (by simp) (by simp)⟩)
      (fun p h₁ h₂ => by
        obtain ⟨hd, h0, hl, -⟩ := disc_avoid (j := 2) (by simp) (p := (rotate 2).toDiffeomorph p)
          (by show rotate 2 p 2 ^ 2 / 4 + rotate 2 p (2 + 1) ^ 2 ≤ 1
              simpa [rotate_apply, show (0 : Fin 3) - 2 = 1 from rfl] using h₁)
          (by show rotate 2 p (2 + 2) = 0
              simpa [rotate_apply, show (2 : Fin 3) + 2 - 2 = 2 from rfl] using h₂)
        refine ⟨hd, ?_⟩
        simp only [A₂, mem_compl_iff, mem_union, hoff0, hoff (true, 0) (by simp), not_or]
        exact ⟨h0, hl 0 (by decide)⟩)
      fun b p hp hm => by
        rw [rotate_image] at hp
        have := (hK₁O hm).2
        simp only [A₁, mem_compl_iff, mem_union, hoff (false, 2) (by simp),
          hoff (true, 2) (by simp), not_or] at this
        cases b
        exacts [this.1.1.2 hp, this.2 hp]
  -- the third
  obtain ⟨τ₃, σ₃, ψ₃, K₃, g₃, hK₃, hK₃O, hfix₃, hτ₃⟩ :=
    exists_leafSlam liftShear isOrientationPreserving_liftShear (O := yGraphDomain)
      (W := (K₁ ∪ K₂)ᶜ) isOpen_yGraphDomain (hK₁.union hK₂).isClosed.isOpen_compl
      (fun p hp => (leaf_avoid (liftShear_image_leaf ▸ mem_image_of_mem liftShear hp)).1)
      (fun p h₁ h₂ i ⟨h₃, h₄⟩ => by
        have hp := profile_mem (p 0 / 2)
        fin_cases i <;> simp [liftShear_apply, h₂] at h₃ h₄ <;> nlinarith [hp.1, hp.2])
      fun b p hp hm => by
        have hp' : p ∈ offComponent (b, 0) := by
          cases b
          · rwa [hoff0, ← liftShear_image_ellipse]
          · rwa [hoff _ (by simp), ← liftShear_image_leaf]
        rcases hm with hm | hm
        · have := (hK₁O hm).2
          simp only [A₁, mem_compl_iff, mem_union, not_or] at this
          cases b
          exacts [this.1.1.1 hp', this.1.2 hp']
        · have := (hK₂O hm).2
          simp only [A₂, mem_compl_iff, mem_union, not_or] at this
          cases b
          exacts [this.1 hp', this.2 hp']
  -- the combination
  obtain ⟨σ', g'⟩ := g₁.combine_of_fixed g₂
    (fun a b => disjoint_left.2 fun x hx hx' => ((hτ₂ b).1 hx').2 ((hτ₁ a).1 hx).1)
    fun b q => hfix₁ _ ((hτ₂ b).1 (mem_range_self q)).2
  obtain ⟨σ'', g''⟩ := g'.combine_of_fixed g₃
    (fun a b => disjoint_left.2 fun x hx hx' => ((hτ₃ b).1 hx').2 <| by
      rcases a with a | a
      exacts [.inl ((hτ₁ a).1 hx).1, .inr ((hτ₂ a).1 hx).1])
    fun b q => by
      have h := ((hτ₃ b).1 (mem_range_self q)).2
      simp only [mem_compl_iff, mem_union, not_or] at h
      show ψ₂ (ψ₁ (τ₃ b q)) = τ₃ b q
      rw [hfix₁ _ h.1, hfix₂ _ h.2]
  let F : Bool × Fin 3 ≃ (Bool ⊕ Bool) ⊕ Bool :=
    { toFun := fun c => ![.inr !c.1, .inl (.inl !c.1), .inl (.inr !c.1)] c.2
      invFun := Sum.elim (Sum.elim (fun b => (!b, 1)) fun b => (!b, 2)) fun b => (!b, 0)
      left_inv := fun c => by revert c; decide
      right_inv := fun c => by rcases c with (b | b) | b <;> simp }
  refine ⟨_, _, _, K₁ ∪ K₂ ∪ K₃, fun c => ?_, g''.reindex F, (hK₁.union hK₂).union hK₃,
    union_subset (union_subset (fun p hp => (hK₁O hp).1) fun p hp => (hK₂O hp).1) hK₃O,
    fun p hp => ?_⟩
  · obtain ⟨b, j⟩ := c
    fin_cases j
    · refine ⟨?_, fun p hp => .inr ((hτ₃ _).1 hp).1⟩
      have h := (hτ₃ !b).2
      rw [Bool.not_not] at h
      cases b
      · rw [liftShear_image_ellipse, ← hoff0] at h; exact h
      · rw [liftShear_image_leaf, ← hoff _ (by simp)] at h; exact h
    · refine ⟨?_, fun p hp => .inl (.inl ((hτ₁ _).1 hp).1)⟩
      have h := (hτ₁ !b).2
      rw [Bool.not_not, rotate_image, ← hoff _ (by simp)] at h
      exact h
    · refine ⟨?_, fun p hp => .inl (.inr ((hτ₂ _).1 hp).1)⟩
      have h := (hτ₂ !b).2
      rw [Bool.not_not, rotate_image, ← hoff _ (by simp)] at h
      exact h
  · simp only [mem_union, not_or] at hp
    show ψ₃ (ψ₂ (ψ₁ p)) = p
    rw [hfix₁ _ hp.1.1, hfix₂ _ hp.1.2, hfix₃ _ hp.2]

end Canon.YGraphModel

namespace Canon

open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- A Y-graph is a positive embedding of the handlebody. -/
theorem IsYGraph.isPositiveEmbeddingOn {e : V → M} (he : IsYGraph o e) :
    Clasper.IsPositiveEmbeddingOn o yGraphDomain e := by
  refine ⟨he.isOpenEmbedding, fun p hp =>
    (he.isLocalDiffeomorphAt p hp).contMDiffAt.contMDiffWithinAt,
    finrank_euclideanSpace_fin, fun p hp => ?_⟩
  obtain ⟨_, h⟩ := he.orientation p hp
  exact (h _).1 (UnknotTube.isPositiveFrame_standard_single p)

/-- A surgery which gives space back by a map that is the identity off a compact part of the
handlebody is carried by finitely many disjoint Y-graphs to a surgery which gives the manifold
back by a map that is the identity off the images of that part. -/
theorem IsYGraphFamily.exists_gluing [T2Space M] {ι κ : Type*} [Finite ι] {e : ι → V → M}
    (he : IsYGraphFamily o e) {θ σ : κ → Circle × ℂ → V} {ψ : V → V} {K : Set V}
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) θ σ ψ)
    (hK : IsCompact K) (hKd : K ⊆ yGraphDomain) (hθ : ∀ k, range (θ k) ⊆ K)
    (hfix : ∀ p ∉ K, ψ p = p) :
    ∃ σ' χ, IsFramedSurgeryGluing o o (fun x : ι × κ => e x.1 ∘ θ x.2) σ' χ ∧
      ∀ p, (∀ i, p ∉ e i '' K) → χ p = p := by
  obtain ⟨σ', χ, h', -, hout⟩ :=
    Clasper.IsPositiveEmbeddingOn.exists_gluing_family_on
      (fun i => (he.yGraph i).isPositiveEmbeddingOn) isOpen_yGraphDomain hKd
      (fun i j hij => (he.disjoint hij).mono (image_mono hKd) (image_mono hKd)) h hK hθ hfix
  exact ⟨σ', χ, h', hout⟩

end Canon
