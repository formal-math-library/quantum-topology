/-
A relation at the wall of the thickened half-plane, moved to a standard small half-ball.
-/
import Canon.Lemmas.Analysis.LocalisedIsotopy
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Skein.SLnWeb.StandardBall
import Canon.Lemmas.Skein.Cut.Shrink
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Surface.HalfSpaceIsotopy

/-!
# The relations at a wall in standard position

Webs which differ by a move in a half-ball at the wall of the thickened half-plane are isotopic
to webs which differ by the same move in a half-ball which, in the coordinates of the cube, is a
small axis-parallel half-cube around the point `(1/2, 1/2, 1/2)`.

The half-disc is shrunk and its germ at the boundary point is straightened by isotopies of the
half-plane; the heights are changed by an isotopy of the line.

## Main result

* `Skein.FramedWeb.IsWallMove.exists_standard`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Skein.SLnCounit

/-! ### The line -/

/-- An increasing change of coordinate is on every interval the end of an isotopy of the line
with compact support. -/
theorem exists_isIsotopy_eq_of_increasing {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) {a b : ℝ} (hab : a < b) :
    ∃ C φ, CompactFamily.IsIsotopy C φ ∧ ∀ t ∈ Icc a b, φ 1 t = g t := by
  set L := |a| + |b| + |g a| + |g b| + 1 with hL
  have hid : ∀ t, 0 < deriv (id : ℝ → ℝ) t := fun t => by simp
  obtain ⟨h₁, hh₁, hh₁', hl₁, hr₁⟩ := RibbonGraphB.exists_smooth_increasing_glue hg contDiff_id hg'
    hid (show b < L by linarith [le_abs_self b, abs_nonneg a, abs_nonneg (g a), abs_nonneg (g b)])
    (show g b < id L by
      simp only [id_eq]; linarith [le_abs_self (g b), abs_nonneg a, abs_nonneg b, abs_nonneg (g a)])
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id hh₁ hid
    hh₁' (show -L < a by linarith [neg_abs_le a, abs_nonneg b, abs_nonneg (g a), abs_nonneg (g b)])
    (show id (-L) < h₁ a by
      rw [hl₁ a hab.le, id_eq]
      linarith [neg_abs_le (g a), abs_nonneg a, abs_nonneg b, abs_nonneg (g b)])
  have hout : ∀ t, t ∉ Icc (-L) L → h t = t := fun t ht => by
    by_cases h0 : -L ≤ t
    · have hLt : L < t := not_le.1 fun h1 => ht ⟨h0, h1⟩
      have : a ≤ t := by linarith [le_abs_self a, abs_nonneg b, abs_nonneg (g a), abs_nonneg (g b)]
      rw [hr t this, hr₁ t hLt.le, id_eq]
    · rw [hl t (not_le.1 h0).le, id_eq]
  let Φ : ℝ → ℝ → ℝ := fun s t => t + s * (h t - t)
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 q.2 :=
    contDiff_snd.add (contDiff_fst.mul ((hh.comp contDiff_snd).sub contDiff_snd))
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (fderiv ℝ (Φ s) t).det := fun s hs t => by
    have h1 : HasDerivAt (Φ s) (1 + s * (deriv h t - 1)) t :=
      (hasDerivAt_id t).add ((((hh.differentiable (by simp) t).hasDerivAt).sub
        (hasDerivAt_id t)).const_mul s)
    rw [ContinuousLinearMap.det, LinearMap.det_ring]
    show 0 < fderiv ℝ (Φ s) t 1
    rw [fderiv_apply_one_eq_deriv, h1.deriv]
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · linarith [hh' t]
    · nlinarith [mul_nonneg hs.1 (hh' t).le]
  have h0 : ∀ t, Φ 0 t = t := fun t => by simp [Φ]
  have hfix : ∀ s t, t ∉ Icc (-L) L → Φ s t = t := fun s t ht => by simp [Φ, hout t ht]
  obtain ⟨hiso, he⟩ := CompactFamily.exists_isIsotopy hΦ h0 isCompact_Icc hfix fun s hs =>
    ⟨CompactFamily.bijective hΦ isCompact_Icc hfix h0 (fun u hu t => (hd u hu t).ne') hs, hd s hs⟩
  refine ⟨_, _, hiso, fun t ht => ?_⟩
  rw [he]
  simp [Φ, hr t ht.1, hl₁ t ht.2]

/-- The members of an isotopy of the line are increasing. -/
theorem deriv_pos_of_isIsotopy {C : Set ℝ} {φ : ℝ → ℝ → ℝ} (h : CompactFamily.IsIsotopy C φ)
    (s t : ℝ) : 0 < deriv (φ s) t := by
  have := h.det_pos s t
  rw [ContinuousLinearMap.det, LinearMap.det_ring] at this
  rw [← fderiv_apply_one_eq_deriv]
  exact this

/-- An increasing function on the line which is `unsquash (1/2 + u)` for `|u| ≤ 1/8`. -/
theorem exists_increasing_unsquash : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ u, 0 < deriv g u) ∧
    ∀ u ∈ Icc (-(1 / 8) : ℝ) (1 / 8), g u = unsquash (1 / 2 + u) := by
  have hmem : ∀ {u : ℝ}, u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → 1 / 2 + u ∈ Ioo (0 : ℝ) 1 :=
    fun hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine Real.exists_increasing_extend (p := -(1 / 4)) (q := 1 / 4) (fun u hu => ?_) (fun u hu => ?_)
    (by norm_num) (by norm_num) (by norm_num)
  · exact ((contDiffAt_unsquash (hmem hu)).comp u
      (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  · have h1 : HasDerivAt (fun u : ℝ => 1 / 2 + u) 1 u := (hasDerivAt_id u).const_add (1 / 2)
    have h2 := (hasDerivAt_unsquash (hmem hu)).comp u h1
    show 0 < deriv (unsquash ∘ fun u => 1 / 2 + u) u
    rw [h2.deriv, mul_one]
    exact div_pos Real.pi_pos (pow_pos (Real.cos_pos_of_mem_Ioo (mul_pi_mem_Ioo (hmem hu))) 2)

/-! ### Germs at a boundary point of the half-plane -/

/-- A smooth map of the plane which keeps the boundary line, with positive Jacobian at the origin
and first diagonal entry nonnegative there, is near the origin the end of an isotopy with compact
support which keeps the two sides of the line. -/
theorem exists_isIsotopy_eq_germ_halfPlane {Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΘ : ContDiff ℝ ∞ Θ) (hline : ∀ z, z 0 = 0 → Θ z 0 = 0)
    (hdet : 0 < (fderiv ℝ Θ 0).det)
    (hnn : 0 ≤ fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0) :
    ∃ ρ > 0, ∃ C φ, CompactFamily.IsIsotopy C φ ∧
      (∀ s z, SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (φ s z)) =
        SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z)) ∧
      ∀ z, ‖z‖ ≤ ρ → φ 1 z = Θ z := by
  set D := fderiv ℝ Θ 0 with hD
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k => EuclideanSpace.single k 1 with he
  set p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k => EuclideanSpace.proj k with hp
  have hz : ∀ z : EuclideanSpace ℝ (Fin 2), z = z 0 • e 0 + z 1 • e 1 := fun z => by
    ext i
    fin_cases i <;> simp [he]
  -- the line is kept by the differential
  have hb : D (e 1) 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p 0 (Θ (t • e 1))) (p 0 (D (e 1))) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t • e 1) (e 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e 1)
      exact (p 0).hasFDerivAt.comp_hasDerivAt 0
        (((hΘ.differentiable (by simp) 0).hasFDerivAt).comp_hasDerivAt_of_eq 0 h2 (by simp))
    have h3 : (fun t : ℝ => p 0 (Θ (t • e 1))) = fun _ => (0 : ℝ) :=
      funext fun t => hline _ (by simp [he])
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const 0 0)
  have hdd : D.det = D (e 0) 0 * D (e 1) 1 := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    rw [show D (EuclideanSpace.single 1 1) 0 = 0 from hb]
    simp [he]
  rw [hdd] at hdet
  set a := D (e 0) 0 with ha
  set c := D (e 0) 1 with hc
  set d := D (e 1) 1 with hd
  have hapos : 0 < a := lt_of_le_of_ne hnn fun h => by
    rw [← h, zero_mul] at hdet
    exact lt_irrefl _ hdet
  have hdpos : 0 < d := pos_of_mul_pos_right hdet hapos.le
  have hp0 : ∀ z, p 0 z = z 0 := fun z => rfl
  have hS₀ := CompactFamily.isLocalised_add_clm (ℓ := p 0) ((a - 1) • (p 0).smulRight (e 0))
    (κ := a - 1) (by simpa using hapos) (fun z => by simp [he, hp, smul_smul, mul_comm, mul_left_comm])
    (fun z hz => by simp [hz])
  have hS₁ := CompactFamily.isLocalised_add_clm (ℓ := p 0) ((d - 1) • (p 1).smulRight (e 1))
    (κ := d - 1) (by simpa using hdpos) (fun z => by simp [he, hp, smul_smul, mul_comm, mul_left_comm])
    (fun z _ => by simp [he, hp])
  have hS₂ := CompactFamily.isLocalised_add_clm (ℓ := p 0) ((c / a) • (p 0).smulRight (e 1))
    (κ := 0) (by norm_num) (fun z => by simp [he, hp]) (fun z _ => by simp [he, hp])
  have hT := CompactFamily.isLocalised_add_const (ℓ := p 0) (v := Θ 0) (hline 0 (by simp))
  have haff : CompactFamily.IsLocalised (p 0) fun z => Θ 0 + D z := by
    have h := hT.comp (hS₂.comp (hS₁.comp hS₀))
    convert h using 1
    funext z
    conv_lhs => rw [hz z, map_add, map_smul, map_smul]
    ext i
    fin_cases i
    · simp [he, hp]
      rw [show D (EuclideanSpace.single 1 1) 0 = 0 from hb]
      ring
    · simp [he, hp]
      field_simp
      ring
  refine CompactFamily.exists_isIsotopy_eq_germ hΘ ?_ haff (Eventually.of_forall hline)
  exact (D.toContinuousLinearEquivOfDetNeZero (hdd ▸ hdet.ne')).injective

/-- An isotopy of the plane which keeps the sides of the boundary line restricts to an isotopy of
the half-plane, which an injective local diffeomorphism implants in a surface. -/
theorem exists_halfPlane_diffeotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [T2Space S] {C : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : CompactFamily.IsIsotopy C φ)
    (hs : ∀ s z, SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (φ s z)) =
      SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z))
    {q : EuclideanHalfSpace 2 → S} (hinj : Injective q)
    (hq : IsLocalDiffeomorph (𝓡∂ 2) I ∞ q) :
    ∃ Ξ : ℝ → S ≃ₘ⟮I, I⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => Ξ p.1 p.2) ∧
      (∀ x, Ξ 0 x = x) ∧
      ∀ s z, ∃ w : EuclideanHalfSpace 2, w.1 = φ s z.1 ∧ Ξ s (q z) = q w := by
  have hs' : ∀ s z, SignType.sign
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (invFun (φ s) z)) =
      SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z) := by
    intro s z
    have h := hs s (invFun (φ s) z)
    rw [Function.rightInverse_invFun (hφ.bijective s).2 z] at h
    exact h.symm
  have hmaps : ∀ {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      (∀ s z, SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (ψ s z)) =
        SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z)) →
      ∀ s (x : EuclideanHalfSpace 2), 0 ≤ ψ s x.1 0 := fun {ψ} hψ s x => by
    have h := hψ s x.1
    simp only [PiLp.proj_apply] at h
    rw [← sign_nonneg_iff, h, sign_nonneg_iff]
    exact x.2
  let k : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun s x => ⟨φ s x.1, hmaps hs s x⟩
  let l : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun s x =>
    ⟨invFun (φ s) x.1, hmaps hs' s x⟩
  have hval : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    Topology.IsClosedEmbedding.subtypeVal
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
  obtain ⟨Ξ, h1, h2, h3, -⟩ := Manifold.exists_diffeomorph_family_implant hinj hq
    (hval.isCompact_preimage hφ.isCompact) (k := k) (l := l)
    (Surface.HalfSpace.contMDiff_prod_of_contDiffOn hφ.contDiff.contDiffOn fun _ _ => rfl)
    (Surface.HalfSpace.contMDiff_prod_of_contDiffOn hφ.inverse.contDiff.contDiffOn fun _ _ => rfl)
    (fun s z => Subtype.ext (Function.rightInverse_invFun (hφ.bijective s).2 z.1))
    (fun s z => Subtype.ext (Function.leftInverse_invFun (hφ.bijective s).1 z.1))
    (fun z => Subtype.ext (hφ.zero z.1)) (fun s z hz => Subtype.ext (hφ.eq_self s z.1 hz))
  exact ⟨Ξ, h1, h2, fun s z => ⟨k s z, rfl, h3 s z⟩⟩

/-- The standard half-ball has unique derivatives. -/
theorem uniqueMDiffOn_standardHalfBall :
    UniqueMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) standardHalfBall := by
  refine UniqueMDiffOn.prod ?_
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc (by norm_num)))
  intro x hx
  have hli : ∀ z : EuclideanHalfSpace 2, (𝓡∂ 2).symm z.1 = z := (𝓡∂ 2).left_inv
  have hset : (extChartAt (𝓡∂ 2) x).symm ⁻¹' standardHalfDisc ∩ range (𝓡∂ 2) =
      {y | 0 ≤ y 0 ∧ ∀ k, |y k| ≤ 3} := by
    ext y
    constructor
    · rintro ⟨h, z, rfl⟩
      exact ⟨z.2, by simpa [chartAt_self_eq, hli] using h⟩
    · rintro ⟨h0, h⟩
      obtain ⟨z, rfl⟩ : y ∈ range (𝓡∂ 2) := (Surface.HalfSpace.mem_range_model_iff y).2 h0
      exact ⟨by simpa [chartAt_self_eq, hli] using h, mem_range_self z⟩
  show UniqueDiffWithinAt ℝ ((extChartAt (𝓡∂ 2) x).symm ⁻¹' standardHalfDisc ∩ range (𝓡∂ 2))
    (extChartAt (𝓡∂ 2) x x)
  rw [hset]
  refine uniqueDiffOn_convex ?_ ⟨!₂[1, 0], ?_⟩ _ ⟨by simpa [chartAt_self_eq] using x.2, by simpa [chartAt_self_eq] using hx⟩
  · intro u hu v hv a b ha hb hab
    refine ⟨?_, fun k => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hu.1, hv.1]
    · have h1 := abs_le.1 (hu.2 k)
      have h2 := abs_le.1 (hv.2 k)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
      constructor <;> nlinarith
  · rw [mem_interior]
    refine ⟨{y | 0 < y 0 ∧ ∀ k, |y k| < 3}, fun y hy => ⟨hy.1.le, fun k => (hy.2 k).le⟩, ?_, ?_⟩
    · simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_iInter_of_finite fun k =>
          isOpen_lt (EuclideanSpace.proj k).continuous.abs continuous_const)
    · refine ⟨by simp, fun k => ?_⟩
      fin_cases k <;> simp

/-- An injective chart at the boundary with the same values on the standard half-disc. -/
theorem exists_injective_halfDisc {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) :
    ∃ ψ' : EuclideanHalfSpace 2 → S,
      IsOrientedHalfDisc o ψ' ∧ Injective ψ' ∧ EqOn ψ' ψ standardHalfDisc := by
  have hloc : ∀ x, ∃ u ∈ 𝓝 x, InjOn ψ u := by
    intro x
    obtain ⟨Φ, hx, hΦ⟩ := hψ.isLocalDiffeomorphAt x
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab =>
      Φ.injOn ha hb (by rw [← hΦ ha, ← hΦ hb, hab])⟩
  obtain ⟨hψs, hψo, hψi, hψb⟩ := hψ
  obtain ⟨T, hT, hBT, hTinj⟩ := hψi.exists_isOpen_superset (isCompact_halfSquare 3)
    (fun x _ => hψs.continuous.continuousAt) (fun x _ => hloc x)
  obtain ⟨δ, hδ, hδT⟩ := exists_halfSquare_subset hT hBT
  have hcs := contMDiff_halfSquareCompress hδ
  have hmem : ∀ x, halfSquareCompress δ x ∈ T := fun x =>
    hδT fun k => (abs_halfSquareCompress_lt hδ x k).le
  refine ⟨fun x => ψ (halfSquareCompress δ x), ⟨hψs.comp hcs, fun x => ?_, fun x hx y hy hxy => ?_,
    fun x => ?_⟩, fun x y hxy => ?_, fun x hx => congrArg ψ (halfSquareCompress_of_mem hδ hx)⟩
  · exact (hψo (halfSquareCompress δ x)).comp (preserves_halfSquareCompress hδ x)
      (hψs.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  · simp only [halfSquareCompress_of_mem hδ hx, halfSquareCompress_of_mem hδ hy] at hxy
    exact hψi hx hy hxy
  · rw [hψb, halfSquareCompress_val_zero_eq_zero_iff hδ]
  · have h := hTinj (hmem x) (hmem y) hxy
    have hk : ∀ k, x.val k = y.val k := fun k =>
      (strictMono_compressLine hδ).injective
        (by rw [← halfSquareCompress_val hδ, h, halfSquareCompress_val hδ])
    exact Subtype.ext (PiLp.ext hk)

/-- A chart at the boundary of the half-plane read in the coordinates of the plane, extended to
the plane. -/
theorem exists_contDiff_extension_halfDisc {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc Skein.halfPlaneOrientation ψ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ Θ ∧
      (∀ x, (ψ x).1 = Θ x.1) ∧ (∀ z, z 0 = 0 → Θ z 0 = 0) ∧ 0 < (fderiv ℝ Θ 0).det ∧
      0 ≤ fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0 := by
  obtain ⟨hψs, hψo, -, hψb⟩ := hψ
  have hf := Manifold.contMDiff_modelSpace_iff.1 hψs
  obtain ⟨G, hG, hGeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace
    (S := (univ : Set ℝ)) convex_univ (by simp) isClosed_univ
    (f := fun x : ℝ × ℝ => (𝓡∂ 2) (ψ ((𝓡∂ 2).symm !₂[-x.2, x.1])))
    (hf.comp (contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_snd.neg
      · exact contDiff_fst).contDiffOn fun x hx =>
        (Surface.HalfSpace.mem_range_model_iff _).2 (by simpa using hx.2))
  rw [univ_prod_univ, contDiffOn_univ] at hG
  let Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => G (z 1, -z 0)
  have hΘ : ContDiff ℝ ∞ Θ := hG.comp
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).prodMk
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg)
  have heq : ∀ x, (ψ x).1 = Θ x.1 := fun x => by
    show _ = G (x.1 1, -x.1 0)
    rw [hGeq _ (mem_univ _) _ (neg_nonpos.2 x.2)]
    have h : (!₂[- -x.1 0, x.1 1] : EuclideanSpace ℝ (Fin 2)) = (𝓡∂ 2) x := by
      ext i
      fin_cases i <;> simp
    rw [h, (𝓡∂ 2).left_inv]
    rfl
  have hdet : 0 < (fderiv ℝ Θ 0).det :=
    (Manifold.Orientation.preserves_ofModel_iff _ hψs.continuous (hΘ.differentiable (by simp))
      fun y hy => by
        obtain ⟨x, rfl⟩ := hy
        rw [(𝓡∂ 2).left_inv]
        exact heq x).1 hψo 0
  refine ⟨Θ, hΘ, heq, fun z hz => ?_, hdet, ?_⟩
  · obtain ⟨x, hx⟩ : z ∈ range (𝓡∂ 2) := (Surface.HalfSpace.mem_range_model_iff _).2 hz.ge
    subst hx
    have h := (hψb x).2 hz
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff] at h
    rw [show (𝓡∂ 2) x = x.1 from rfl, ← heq x]
    exact h
  · have h1 : HasDerivWithinAt (fun t : ℝ => (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (Θ (t • EuclideanSpace.single 0 1)))
        (fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0) (Ici 0) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.single 0 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
      exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        ℝ).hasFDerivAt.comp_hasDerivAt 0 (((hΘ.differentiable (by simp) 0).hasFDerivAt
          ).comp_hasDerivAt_of_eq 0 h2 (by simp))).hasDerivWithinAt
    have h3 := hasDerivWithinAt_iff_tendsto_slope.1 h1
    have : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
      rw [Ici_sdiff_left]
      infer_instance
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have h00 : Θ 0 0 = 0 := by
      obtain ⟨x, hx⟩ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ range (𝓡∂ 2) :=
        (Surface.HalfSpace.mem_range_model_iff _).2 (by simp)
      have h := (hψb x).2 (by rw [show x.1 = 0 from hx]; simp)
      rw [Manifold.mem_boundary_euclideanHalfSpace_iff, heq x, show x.1 = 0 from hx] at h
      exact h
    obtain ⟨x, hx⟩ : t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈ range (𝓡∂ 2) :=
      (Surface.HalfSpace.mem_range_model_iff _).2 (by simpa using ht0)
    have h4 : 0 ≤ Θ (t • EuclideanSpace.single 0 1) 0 := by
      rw [← hx, show (𝓡∂ 2) x = x.1 from rfl, ← heq x]
      exact (ψ x).2
    simp only [slope, vsub_eq_sub, sub_zero, PiLp.proj_apply, zero_smul, h00, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht0) h4

/-- The diagonal map of the plane with the same increasing function in both coordinates is near
the origin the end of an isotopy which keeps the sides. -/
theorem exists_isIsotopy_diagonal {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : 0 < deriv g 0)
    (hg0 : g 0 = 0) :
    ∃ ρ > 0, ∃ C φ, CompactFamily.IsIsotopy C φ ∧
      (∀ s z, SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (φ s z)) =
        SignType.sign ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z)) ∧
      ∀ z, ‖z‖ ≤ ρ → φ 1 z = !₂[g (z 0), g (z 1)] := by
  have hT : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[g (z 0), g (z 1)] : EuclideanSpace ℝ (Fin 2)) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> exact hg.comp (EuclideanSpace.proj _ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[g (z 0), g (z 1)] : EuclideanSpace ℝ (Fin 2)))
      (deriv g 0 • ContinuousLinearMap.id ℝ _) 0 := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    refine hasFDerivWithinAt_univ.2 ?_
    have h := ((hg.differentiable (by simp) 0).hasDerivAt).comp_hasFDerivAt_of_eq
      (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (by simp)
    fin_cases i
    all_goals exact h.congr_fderiv (by ext v; simp)
  refine exists_isIsotopy_eq_germ_halfPlane hT (fun z hz => by simp [hz, hg0]) ?_ ?_
  · rw [hd.fderiv, ContinuousLinearMap.det]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    positivity
  · rw [hd.fderiv]
    simp [hg'.le]

end Skein.SLnCounit

namespace Skein.FramedWeb

open SLnCounit

variable {n : ℕ}

/-- **A relation at a wall in standard position.**  Webs in the thickened half-plane which differ
by a move in a half-ball at the wall are, compatibly with the pictures and the heights of the
ends, isotopic to webs which differ by the same move in a half-ball that is a small axis-parallel
half-cube in the coordinates of the cube. -/
theorem IsWallMove.exists_standard {ι : Type*}
    {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)}
    {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : IsWallMove Skein.halfPlaneOrientation W A V T) :
    ∃ (ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (f : ℝ → ℝ) (r : ℝ)
      (W' : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
      0 < r ∧ r ≤ 1 / 32 ∧ IsOrientedHalfDisc Skein.halfPlaneOrientation ψ ∧ IsHeightChange f ∧
      (∀ p ∈ standardHalfBall, cubeCoord (Prod.map ψ f p) =
        (1 / 2 + r * p.2, 1 / 2 + r * p.1.1 1, 1 / 2 - r * p.1.1 0)) ∧
      (∀ i, (W i).Isotopic (W' i)) ∧
      (∀ i, (W' i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i)) ∧
      (∀ i j, AgreeOutside (Prod.map ψ f '' standardHalfBall) (W' i) (W' j)) ∧
      ∀ i, NoEndBetween (𝓡∂ 2) ((W' i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
        {(ψ 0, f (-1))} {(ψ 0, f 1)} := by
  obtain ⟨ψ₀, f, hψ₀, hf, hpic₀, hagree₀, hbetween₀⟩ := h
  obtain ⟨ψ, hψ, hinj, heq⟩ := exists_injective_halfDisc hψ₀
  have hmap : EqOn (Prod.map ψ f) (Prod.map ψ₀ f) standardHalfBall := fun p hp =>
    Prod.ext (heq hp.1) rfl
  have hdiff : ∀ {χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {u : ℝ → ℝ},
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ → ContDiff ℝ ∞ u →
      MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ u) :=
    fun hχ hu => (hχ.prodMap hu.contMDiff).mdifferentiable (by simp)
  have hpic : ∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i) :=
    fun i => (hpic₀ i).congr uniqueMDiffOn_standardHalfBall (hdiff hψ₀.1 hf.1) (hdiff hψ.1 hf.1)
      hmap
  have hagree : ∀ i j, AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W j) := fun i j => by
    rw [hmap.image_eq]
    exact hagree₀ i j
  have h0mem : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := fun k => by
    rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]
    simp
  have hbetween : ∀ i, NoEndBetween (𝓡∂ 2) ((W i).carrier \ Prod.map ψ f '' standardHalfBall)
      (ψ 0) {(ψ 0, f (-1))} {(ψ 0, f 1)} := fun i => by
    rw [hmap.image_eq, heq h0mem]
    exact hbetween₀ i
  -- the half-disc
  obtain ⟨Θ, hΘ, hΘeq, hline, hdet, hnn⟩ := exists_contDiff_extension_halfDisc hψ
  obtain ⟨ρ₁, hρ₁, C₁, φ₁, hφ₁, hs₁, he₁⟩ :=
    exists_isIsotopy_eq_germ_halfPlane hΘ hline hdet hnn
  obtain ⟨g, hg, hg', hgeq⟩ := exists_increasing_unsquash
  have hg0 : g 0 = 0 := by
    rw [hgeq 0 ⟨by norm_num, by norm_num⟩]
    simp [unsquash]
  obtain ⟨ρ₂, hρ₂, C₂, φ₂, hφ₂, hs₂, he₂⟩ := exists_isIsotopy_diagonal hg (hg' 0) hg0
  set r : ℝ := min (min ρ₁ ρ₂ / 6) (1 / 32) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨C₃, φ₃, hφ₃, hs₃, he₃⟩ := (CompactFamily.isLocalised_add_clm
    (ℓ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    ((r - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (κ := r - 1)
    (by simpa using hr) (fun x => by simp) fun x hx => by simp [hx]) 6
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := fun x => hψ.isLocalDiffeomorphAt x
  obtain ⟨Ξa, hXa, hXa0, hXaq⟩ := exists_halfPlane_diffeotopy hφ₃ hs₃ hinj hloc
  obtain ⟨Ξb, hXb, hXb0, hXbq⟩ := exists_halfPlane_diffeotopy (hφ₂.comp hφ₁.inverse)
    (fun s z => by
      rw [hs₂ s]
      have h := hs₁ s (invFun (φ₁ s) z)
      rw [Function.rightInverse_invFun (hφ₁.bijective s).2 z] at h
      exact h.symm)
    injective_id (Diffeomorph.refl (𝓡∂ 2) (EuclideanHalfSpace 2) ∞).isLocalDiffeomorph
  have hsurf : ∀ x ∈ standardHalfDisc, (Ξb 1 (Ξa 1 (ψ x))).1 = !₂[g (r * x.1 0), g (r * x.1 1)] := by
    intro x hx
    have hx' : ∀ k, |x.1 k| ≤ 3 := hx
    have hn : ‖x.1‖ ≤ 6 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hx' 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx' 1) 2
      simp only [Real.norm_eq_abs]
      nlinarith
    have hrx : ‖r • x.1‖ ≤ min ρ₁ ρ₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖x.1‖ ≤ min ρ₁ ρ₂ / 6 * 6 :=
            mul_le_mul (min_le_left _ _) hn (norm_nonneg _) (by positivity)
        _ = min ρ₁ ρ₂ := by ring
    obtain ⟨w, hw, hw'⟩ := hXaq 1 x
    obtain ⟨v, hv, hv'⟩ := hXbq 1 (ψ w)
    rw [hw', show Ξb 1 (ψ w) = v from hv', hv, hΘeq w, hw, he₃ _ hn]
    simp only [show x.1 + ((r - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x.1 =
      r • x.1 by simp [sub_smul]]
    rw [← he₁ _ (hrx.trans (min_le_left _ _)), Function.leftInverse_invFun (hφ₁.bijective 1).1,
      he₂ _ (hrx.trans (min_le_right _ _))]
    simp
  -- the heights
  obtain ⟨C₄, φ₄, hφ₄, he₄⟩ := exists_isIsotopy_eq_of_increasing hf.1 hf.2
    (show (-3 : ℝ) < 3 by norm_num)
  have hgr : ∀ t, HasDerivAt (fun t => g (r * t)) (deriv g (r * t) * r) t := fun t => by
    exact ((hg.differentiable (by simp) _).hasDerivAt).comp t
      (by simpa using (hasDerivAt_id t).const_mul r)
  obtain ⟨C₅, φ₅, hφ₅, he₅⟩ := exists_isIsotopy_eq_of_increasing
    (g := fun t => g (r * t)) (hg.comp (contDiff_const.mul contDiff_id))
    (fun t => by rw [(hgr t).deriv]; exact mul_pos (hg' _) hr) (show (-3 : ℝ) < 3 by norm_num)
  have hφ : CompactFamily.IsIsotopy _ _ := hφ₅.comp hφ₄.inverse
  have hsm : ∀ {k : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => k q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => k p.1 p.2 := by
    intro k hk
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hk.contMDiff
  obtain ⟨Ξh, hXh, hXh0, hXhq, -⟩ := Manifold.exists_diffeomorph_family_implant injective_id
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph hφ.isCompact (hsm hφ.contDiff)
    (hsm hφ.inverse.contDiff) (fun s => Function.rightInverse_invFun (hφ.bijective s).2)
    (fun s => Function.leftInverse_invFun (hφ.bijective s).1) hφ.zero hφ.eq_self
  have hXhd : ∀ s t, 0 < deriv (Ξh s) t := fun s t => by
    rw [show (Ξh s : ℝ → ℝ) = _ from funext (hXhq s)]
    exact deriv_pos_of_isIsotopy hφ s t
  have hXhdiff : ∀ s, Differentiable ℝ (Ξh s) := fun s =>
    (Ξh s).contMDiff.contDiff.differentiable (by simp)
  have hheight : ∀ t ∈ Icc (-3 : ℝ) 3, Ξh 1 (f t) = g (r * t) := fun t ht => by
    rw [show Ξh 1 (f t) = _ from hXhq 1 (f t)]
    simp only [← he₄ t ht, Function.leftInverse_invFun (hφ₄.bijective 1).1 t, he₅ t ht, id_eq]
  -- the moves
  let G : ℝ → EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
    fun s => (Ξa s).trans (Ξb s)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => G p.1 p.2 := hXb.comp (contMDiff_fst.prodMk hXa)
  have hG0 : ∀ x, G 0 x = x := fun x => by simp [G, hXa0, hXb0]
  let Ψ₁ := fun s => (G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let Ψ₂ := fun s => (Diffeomorph.refl (𝓡∂ 2) (EuclideanHalfSpace 2) ∞).prodCongr (Ξh s)
  obtain ⟨W₁, hW₁⟩ := exists_isotopic_family W (Ψ := Ψ₁)
    ((hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
    (fun x => Prod.ext (hG0 x.1) rfl) fun s => respectsWalls_prodMap_id (G s)
  obtain ⟨W₂, hW₂⟩ := exists_isotopic_family W₁ (Ψ := Ψ₂)
    ((contMDiff_fst.comp contMDiff_snd).prodMk
      (hXh.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
    (fun x => Prod.ext rfl (hXh0 x.2)) fun s => respectsWalls_id_prodMap (hXhdiff s) (hXhd s)
  have hGpres := Manifold.Orientation.preserves_of_diffeomorph_family
    Skein.halfPlaneOrientation G hG (Diffeomorph.ext hG0) 1
  have hcomp : Prod.map (G 1 ∘ ψ) (Ξh 1 ∘ f) = Ψ₂ 1 ∘ Ψ₁ 1 ∘ Prod.map ψ f := rfl
  refine ⟨G 1 ∘ ψ, Ξh 1 ∘ f, r, W₂, hr, min_le_right _ _,
    ⟨(G 1).contMDiff.comp hψ.1, fun x => (hGpres _).comp (hψ.2.1 x)
      ((G 1).mdifferentiable (by simp) _) (hψ.1.mdifferentiable (by simp) _),
      ((G 1).injective.comp hinj).injOn,
      fun x => (KRel.mem_boundary_diffeomorph_iff (G 1) _).trans (hψ.2.2.2 x)⟩,
    ⟨(Ξh 1).contMDiff.contDiff.comp hf.1, fun t => ?_⟩, fun p hp => ?_,
    fun i => .trans _ _ _ (hW₁ i).1 (hW₂ i).1, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [deriv_comp t (hXhdiff 1 _) (hf.1.differentiable (by simp) _)]
    exact mul_pos (hXhd 1 _) (hf.2 t)
  · obtain ⟨hx, ht⟩ := hp
    have hb : ∀ u : ℝ, |u| ≤ 3 → r * u ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := fun u hu => by
      have hr32 : r ≤ 1 / 32 := min_le_right _ _
      obtain ⟨h1, h2⟩ := abs_le.1 hu
      exact ⟨by nlinarith, by nlinarith⟩
    have hI : ∀ {u : ℝ}, u ∈ Icc (-(1 / 8) : ℝ) (1 / 8) → 1 / 2 + u ∈ Ioo (0 : ℝ) 1 :=
      fun hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hx0 := hb _ (hx 0)
    have hneg : squash (-g (r * p.1.1 0)) = 1 / 2 - r * p.1.1 0 := by
      have hmem : 1 / 2 - r * p.1.1 0 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
      rw [hgeq _ hx0, ← squash_unsquash hmem]
      congr 1
      simp [unsquash]
    show (squash (Ξh 1 (f p.2)), squash ((Ξb 1 (Ξa 1 (ψ p.1))).1 1),
      squash (-(Ξb 1 (Ξa 1 (ψ p.1))).1 0)) = _
    rw [hsurf p.1 hx, hheight p.2 ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hneg, hgeq _ (hb _ (hx 1)),
      hgeq _ (hb _ (abs_le.2 ⟨ht.1, ht.2⟩)), squash_unsquash (hI (hb _ (hx 1))),
      squash_unsquash (hI (hb _ (abs_le.2 ⟨ht.1, ht.2⟩)))]
  · rw [hcomp]
    exact ((hpic i).image (Ψ₁ 1) (hdiff hψ.1 hf.1) (hW₁ i).2.1 (hW₁ i).2.2.1
      (hW₁ i).2.2.2).image (Ψ₂ 1)
      (((Ψ₁ 1).mdifferentiable (by simp)).comp (hdiff hψ.1 hf.1))
      (hW₂ i).2.1 (hW₂ i).2.2.1 (hW₂ i).2.2.2
  · rw [hcomp, image_comp, image_comp]
    exact ((hagree i j).image (Ψ₁ 1) (hW₁ i).2.1 (hW₁ i).2.2.1 (hW₁ i).2.2.2 (hW₁ j).2.1
      (hW₁ j).2.2.1 (hW₁ j).2.2.2).image (Ψ₂ 1) (hW₂ i).2.1 (hW₂ i).2.2.1 (hW₂ i).2.2.2
      (hW₂ j).2.1 (hW₂ j).2.2.1 (hW₂ j).2.2.2
  · rw [hcomp, image_comp, image_comp, carrier_image (Ψ₂ 1) (hW₂ i).2.1,
      carrier_image (Ψ₁ 1) (hW₁ i).2.1, ← image_sdiff (f := ⇑(Ψ₂ 1)) (Ψ₂ 1).injective,
      ← image_sdiff (f := ⇑(Ψ₁ 1)) (Ψ₁ 1).injective, ← image_comp]
    exact (hbetween i).image ((hψ.2.2.2 0).2 (by rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]; simp))
      (G 1) (f := Ξh 1) (strictMono_of_deriv_pos (hXhd 1))

end Skein.FramedWeb
