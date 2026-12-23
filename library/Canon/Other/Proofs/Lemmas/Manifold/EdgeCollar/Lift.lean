import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.SideBand
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace

/-!
# Half bands read in the triangle

A half band along a side of a face is a smooth parametrisation of a one-sided neighbourhood of the
edge inside the face, up to the edge; the upper half of a band is one. It lifts to the closed
sector of the standard triangle along the side: continuously and injectively, smoothly with
positive Jacobian off the edge, which runs along the side from its first end to its second.

## Main declarations

* `Canon.IdealTriangulation.HalfBand`, `Canon.IdealTriangulation.SideBand.toHalfBand`
* `Canon.IdealTriangulation.HalfBand.lift`
* `Canon.IdealTriangulation.HalfBand.exists_lift_line`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- If a frame and a combination of it are both positive, the combination has positive
determinant. -/
lemma MarkedSurface.det_pos_of_isPositiveFrame {S : MarkedSurface} {x : S.carrier}
    {u v : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ} (h : IsPositiveFrame x u v)
    (h' : IsPositiveFrame x (a • u + b • v) (c • u + d • v)) : 0 < a * d - b * c := by
  obtain ⟨k, -, hiff⟩ := exists_isPositiveFrame_iff x
  have h₁ := (hiff _ _).1 h
  have h₂ := (hiff _ _).1 h'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₂
  by_contra hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h₁.le (not_lt.1 hle)]

/-- A closed sector contains only the two vertices of its side. -/
lemma stdTriangleVertex_mem_closedSector {j k : Fin 3}
    (h : stdTriangleVertex j ∈ stdTriangleClosedSector k) : j = k ∨ j = k + 1 := by
  obtain ⟨-, a, b⟩ := h
  fin_cases j <;> fin_cases k <;>
    simp [stdTriangleCoord, stdTriangleVertex, Fin.add_def] at * <;> linarith

/-- The point at parameter `θ` of a side, read in the orthogonal frame of the side, lies on the
axis, and a point of the open triangle lies above it. -/
lemma sideDirection_cross (k : Fin 3) (θ θ₀ : ℝ) :
    (sideDirection k 0 * (sidePath k θ - sidePath k θ₀) 1 -
      sideDirection k 1 * (sidePath k θ - sidePath k θ₀) 0 = 0) ∧
    ∀ w ∈ stdTriangleInterior, 0 < sideDirection k 0 * (w - sidePath k θ₀) 1 -
      sideDirection k 1 * (w - sidePath k θ₀) 0 := by
  constructor
  · fin_cases k <;> simp [sidePath, sideDirection, stdTriangleVertex, Fin.add_def]
  · rintro w ⟨h₀, h₁, h₂⟩
    fin_cases k <;> simp [sidePath, sideDirection, stdTriangleVertex, Fin.add_def] <;> linarith

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A half band along a side of a face: an injective smooth map of the closed upper half plane with
injective differentials, positive and open on the open half, which goes into the sector of the
face along the side, while the line runs over the edge and each end of the half plane shrinks to a
marked point. These are the ends of the side, the line running from the first to the second
(`tendsto_face`). -/
structure HalfBand (p : Fin T.numFaces × Fin 3) where
  /-- The half band. -/
  toFun : ℝ × ℝ → S.carrier
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun {z | 0 ≤ z.2}
  injOn : InjOn toFun {z | 0 ≤ z.2}
  injective_mfderivWithin : ∀ z : ℝ × ℝ, 0 ≤ z.2 →
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun {z | 0 ≤ z.2} z)
  isPositiveFrame : ∀ z : ℝ × ℝ, 0 < z.2 → MarkedSurface.IsPositiveFrame (toFun z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun z (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun z (0, 1))
  isOpen_image : ∀ A, IsOpen A → A ⊆ {z | 0 < z.2} → IsOpen (toFun '' A)
  range_line : range (fun s => toFun (s, 0)) = (T.edge (T.side p.1 p.2)).inner
  tendsto_left : ∃ m ∈ S.marked, Tendsto toFun (atBot ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 m)
  tendsto_right : ∃ m ∈ S.marked, Tendsto toFun (atTop ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 m)
  upper : ∀ z, 0 < z.2 → toFun z ∈ T.face p.1 '' stdTriangleSector p.2

variable {T}

/-- The upper half of a band is a half band. -/
def SideBand.toHalfBand {p : Fin T.numFaces × Fin 3} (B : T.SideBand p) : T.HalfBand p where
  toFun := B.toFun
  contMDiffOn := B.contMDiff.contMDiffOn
  injOn := B.isOpenEmbedding.injective.injOn
  injective_mfderivWithin z hz := by
    set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun z
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) {z : ℝ × ℝ | 0 ≤ z.2} z := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt, show {z : ℝ × ℝ | 0 ≤ z.2} =
        univ ×ˢ Ici (0 : ℝ) by ext; simp]
      exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)
    rw [mfderivWithin_eq_mfderiv hu ((B.contMDiff z).mdifferentiableAt (by simp))]
    exact MarkedSurface.injective_of_isPositiveFrame (A := A.toLinearMap)
      (u := (1, 0)) (v := (0, 1)) (fun w => ⟨w.1, w.2, by simp⟩) (B.isPositiveFrame z)
  isPositiveFrame z _ := B.isPositiveFrame z
  isOpen_image A hA _ := B.isOpenEmbedding.isOpenMap A hA
  range_line := B.range_line
  tendsto_left := ⟨_, T.face_vertex_mem_marked _ _,
    B.tendsto_left.mono_left (prod_mono le_rfl le_top)⟩
  tendsto_right := ⟨_, T.face_vertex_mem_marked _ _,
    B.tendsto_right.mono_left (prod_mono le_rfl le_top)⟩
  upper := B.upper

namespace HalfBand

variable {p : Fin T.numFaces × Fin 3} (B : T.HalfBand p)

/-- The band pulled back to the triangle of its face; only the values on the closed upper half
plane matter. -/
def lift (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  invFunOn (T.face p.1) (stdTriangleSector p.2 ∪ stdTriangleSide p.2) (B.toFun z)

/-- A point of the closed upper half is the image of a point of the sector or of the side. -/
lemma exists_mem_of_nonneg {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    ∃ w ∈ stdTriangleSector p.2 ∪ stdTriangleSide p.2, T.face p.1 w = B.toFun z := by
  obtain ⟨s, t⟩ := z
  rcases (show (0 : ℝ) ≤ t from hz).eq_or_lt with rfl | h
  · obtain ⟨w, hw, e⟩ := (T.face_side p.1 p.2).surjOn (B.range_line ▸ mem_range_self s)
    exact ⟨w, .inr hw, e⟩
  · obtain ⟨w, hw, e⟩ := B.upper (s, t) h
    exact ⟨w, .inl hw, e⟩

/-- The face carries the lift to the band. -/
lemma face_lift {z : ℝ × ℝ} (hz : 0 ≤ z.2) : T.face p.1 (B.lift z) = B.toFun z :=
  invFunOn_eq (B.exists_mem_of_nonneg hz)

/-- Off the middle line the lift lies in the sector. -/
lemma lift_mem_sector {z : ℝ × ℝ} (hz : 0 < z.2) : B.lift z ∈ stdTriangleSector p.2 := by
  refine (invFunOn_mem (B.exists_mem_of_nonneg hz.le)).resolve_right fun h => ?_
  have h' : T.face p.1 (B.lift z) ∈ (T.edge (T.side p.1 p.2)).inner := (T.face_side _ _).mapsTo h
  rw [B.face_lift hz.le] at h'
  obtain ⟨w, hw, e⟩ := B.upper z hz
  exact disjoint_left.1 (T.edge_face_disjoint _ _) h' ⟨w, hw.1, e⟩

/-- On the middle line the lift lies on the side. -/
lemma lift_mem_side (s : ℝ) : B.lift (s, 0) ∈ stdTriangleSide p.2 := by
  refine (invFunOn_mem (B.exists_mem_of_nonneg (z := (s, 0)) le_rfl)).resolve_left fun h => ?_
  exact disjoint_left.1 (T.edge_face_disjoint _ _) (B.range_line ▸ mem_range_self s)
    ⟨_, h.1, B.face_lift (z := (s, 0)) le_rfl⟩

/-- The lift lies in the closed sector. -/
lemma lift_mem_closedSector {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    B.lift z ∈ stdTriangleClosedSector p.2 := by
  rcases invFunOn_mem (B.exists_mem_of_nonneg hz) with h | h
  · exact stdTriangleSector_subset_closedSector _ h
  · have h' : B.lift z ∈ stdTriangleSide p.2 := h
    rw [← sidePath_image] at h'
    obtain ⟨θ, ⟨h₀, h₁⟩, e⟩ := h'
    refine ⟨stdTriangleSide_subset _ h, ?_, ?_⟩ <;> rw [← e] <;>
      simp only [stdTriangleCoord_sidePath] <;>
      generalize p.2 = k <;> fin_cases k <;> simp [Fin.add_def] <;> linarith

/-- The lift is the only point of the closed sector over the band. -/
lemma eq_lift {z : ℝ × ℝ} {w : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z.2)
    (hw : w ∈ stdTriangleClosedSector p.2) (e : T.face p.1 w = B.toFun z) : w = B.lift z := by
  obtain ⟨s, t⟩ := z
  rcases (show (0 : ℝ) ≤ t from hz).eq_or_lt with rfl | h
  · obtain ⟨j, hj, -⟩ := T.exists_side_of_face_mem_inner (i := T.side p.1 p.2) hw.1
      (e ▸ B.range_line ▸ mem_range_self s)
    obtain rfl := eq_of_mem_side_of_mem_closedSector hj hw
    exact (T.face_side p.1 p.2).injOn hj (B.lift_mem_side s) (e.trans (B.face_lift hz).symm)
  · exact (T.eq_of_face_eq_interior hw.1 (B.lift_mem_sector (z := (s, t)) h).1
      (e.trans (B.face_lift hz).symm)).2

/-- The lift is continuous on the closed upper half plane. -/
lemma continuousOn_lift : ContinuousOn B.lift {z | 0 ≤ z.2} := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨{z : ℝ × ℝ | 0 ≤ z.2} ∩ B.toFun ⁻¹'
    (T.face p.1 '' (stdTriangleClosedSector p.2 ∩ C)), ?_, ?_⟩
  · exact B.contMDiffOn.continuousOn.preimage_isClosed_of_isClosed
      (isClosed_le continuous_const continuous_snd)
      (((isCompact_stdTriangleClosedSector _).inter_right hC).image_of_continuousOn
        ((T.face_continuousOn _).mono fun w hw => hw.1.1)).isClosed
  · ext z
    refine ⟨fun ⟨hzC, hz⟩ => ⟨⟨hz, _, ⟨B.lift_mem_closedSector hz, hzC⟩, B.face_lift hz⟩, hz⟩,
      fun ⟨⟨_, w, ⟨hw, hwC⟩, e⟩, hz⟩ => ⟨?_, hz⟩⟩
    rw [mem_preimage, ← B.eq_lift hz hw e]
    exact hwC

/-- The lift is injective on the closed upper half plane. -/
lemma injOn_lift : InjOn B.lift {z | 0 ≤ z.2} := fun z hz w hw h =>
  B.injOn hz hw (by rw [← B.face_lift hz, ← B.face_lift hw, h])

/-- Off the middle line the lift is smooth with positive Jacobian. -/
lemma contDiffAt_lift {z : ℝ × ℝ} (hz : 0 < z.2) : ContDiffAt ℝ ∞ B.lift z ∧
    0 < fderiv ℝ B.lift z (1, 0) 0 * fderiv ℝ B.lift z (0, 1) 1 -
      fderiv ℝ B.lift z (0, 1) 0 * fderiv ℝ B.lift z (1, 0) 1 := by
  set U : Set (ℝ × ℝ) := {z | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  set P : S.carrier → ℝ × ℝ := invFunOn B.toFun U
  set g : S.carrier → EuclideanSpace ℝ (Fin 2) := B.lift ∘ P
  have hle : U ⊆ {z | 0 ≤ z.2} := fun u hu => (show (0 : ℝ) < u.2 from hu).le
  have hinv : ∀ u ∈ U, P (B.toFun u) = u := (B.injOn.mono hle).leftInvOn_invFunOn
  have hint : B.lift z ∈ stdTriangleInterior := (B.lift_mem_sector hz).1
  have hF : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (T.face p.1) (B.lift z) :=
    (T.face_contMDiffOn p.1).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hint)
  have hgz : g (T.face p.1 (B.lift z)) = B.lift z := by
    simp only [g, Function.comp_apply, B.face_lift hz.le, hinv z hz]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face p.1) (B.lift z)
  have hD : MarkedSurface.IsPositiveFrame (T.face p.1 (B.lift z))
      (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)) :=
    T.face_positive _ _ hint
  have hexp : ∀ v, D v =
      v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have hDi : Injective D :=
    MarkedSurface.injective_of_isPositiveFrame (A := D.toLinearMap)
      (u := EuclideanSpace.single 0 1) (v := EuclideanSpace.single 1 1)
      (fun w => ⟨w 0, w 1, by ext i; fin_cases i <;> simp⟩) hD
  have hev : ∀ᶠ w in 𝓝 (B.toFun z), w ∈ B.toFun '' U :=
    (B.isOpen_image _ hU subset_rfl).mem_nhds (mem_image_of_mem _ hz)
  have hPc : ContinuousAt P (B.toFun z) := by
    refine continuousAt_def.2 fun A hA => ?_
    obtain ⟨A', hA', hA'o, hzA⟩ := mem_nhds_iff.1 hA
    rw [hinv z hz] at hzA
    refine mem_of_superset ((B.isOpen_image _ (hA'o.inter hU) inter_subset_right).mem_nhds
      (mem_image_of_mem _ ⟨hzA, hz⟩)) ?_
    rintro _ ⟨u, ⟨huA, hu⟩, rfl⟩
    exact hA' (by rwa [hinv u hu])
  have hgc : ContinuousAt g (T.face p.1 (B.lift z)) := by
    rw [B.face_lift hz.le]
    refine ContinuousAt.comp ?_ hPc
    rw [hinv z hz]
    exact B.continuousOn_lift.continuousAt
      (mem_of_superset (hU.mem_nhds hz) fun u hu => (show (0 : ℝ) < u.2 from hu).le)
  have hright : ∀ᶠ w in 𝓝 (T.face p.1 (B.lift z)), T.face p.1 (g w) = w := by
    rw [B.face_lift hz.le]
    filter_upwards [hev] with w ⟨u, hu, e⟩
    simp only [← e, g, Function.comp_apply, hinv u hu, B.face_lift (hle hu)]
  have hgs := MarkedSurface.contMDiffAt_of_rightInverse (by simp) hF hDi hgc hgz hright
  rw [B.face_lift hz.le] at hgs
  have hl : B.lift =ᶠ[𝓝 z] g ∘ B.toFun := eventually_of_mem (hU.mem_nhds hz) fun u hu => by
    simp only [g, Function.comp_apply, hinv u hu]
  have hls : ContDiffAt ℝ ∞ B.lift z :=
    ((hgs.comp z (B.contMDiffOn.contMDiffAt (mem_of_superset (hU.mem_nhds hz) hle))
      ).congr_of_eventuallyEq hl).contDiffAt
  refine ⟨hls, ?_⟩
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ B.lift z
  have hchain : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun z (D.comp L) := by
    refine HasMFDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (hU.mem_nhds hz)
      fun u hu => (B.face_lift (show (0 : ℝ) < u.2 from hu).le).symm)
    exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hls.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hpos : MarkedSurface.IsPositiveFrame (B.toFun z) (D (L (1, 0))) (D (L (0, 1))) := by
    have h := B.isPositiveFrame z hz
    rw [hchain.mfderiv] at h
    exact h
  rw [hexp (L (1, 0)), hexp (L (0, 1)), ← B.face_lift hz.le] at hpos
  linarith [MarkedSurface.det_pos_of_isPositiveFrame hD hpos]

/-- The middle line lifts to the side, run through from its first end to its second. -/
theorem exists_lift_line : ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ range θ = Ioo 0 1 ∧
    ∀ s, B.lift (s, 0) = sidePath p.2 (θ s) := by
  set k := p.2
  choose θ hθ hθe using fun s => (sidePath_image k).superset (B.lift_mem_side s)
  have hn := sideDirection_normSq_pos k
  -- the parameter is linear in the point
  have hθv : ∀ s, θ s * (sideDirection k 0 * sideDirection k 0 +
      sideDirection k 1 * sideDirection k 1) =
      sideDirection k 0 * (B.lift (s, 0) - stdTriangleVertex k) 0 +
        sideDirection k 1 * (B.lift (s, 0) - stdTriangleVertex k) 1 := fun s => by
    rw [← hθe s]
    simp [sidePath, sideDirection]
    ring
  have hθc : Continuous θ := by
    have hc : Continuous fun s : ℝ => B.lift (s, 0) :=
      B.continuousOn_lift.comp_continuous (by fun_prop) fun s => (le_refl (0 : ℝ) :)
    have heq : θ = fun s => (sideDirection k 0 * (B.lift (s, 0) - stdTriangleVertex k) 0 +
        sideDirection k 1 * (B.lift (s, 0) - stdTriangleVertex k) 1) /
        (sideDirection k 0 * sideDirection k 0 + sideDirection k 1 * sideDirection k 1) :=
      funext fun s => by rw [eq_div_iff hn.ne', hθv]
    rw [heq]
    exact ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
      (hc.sub continuous_const))).add (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp
      (hc.sub continuous_const)))).div_const _
  have hθi : Injective θ := fun s s' h => by
    have := B.injOn_lift (show ((s, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
      (show ((s', 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
      (by rw [← hθe s, ← hθe s', h])
    exact congrArg Prod.fst this
  have hmono : StrictMono θ := by
    refine (hθc.strictMono_of_inj hθi).resolve_right fun hanti => ?_
    -- read a box at the middle of the line in the orthogonal frame of the side
    set d := sideDirection k
    set q := sidePath k (θ 0) with hq
    let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (d 0 • EuclideanSpace.proj (0 : Fin 2) + d 1 • EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (1 : ℂ) +
        (d 0 • EuclideanSpace.proj (1 : Fin 2) - d 1 • EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight Complex.I
    have hℓ : ∀ w, (ℓ w).re = d 0 * w 0 + d 1 * w 1 ∧ (ℓ w).im = d 0 * w 1 - d 1 * w 0 :=
      fun w => by simp [ℓ]
    let H : ℝ × ℝ → ℂ := fun v => ℓ (B.lift v - q)
    have hsub : halfSquare 1 ⊆ {z | 0 ≤ z.2} := fun v hv => hv.2.1
    have hℓi : Injective ℓ := fun v w h => by
      have h₀ := congrArg Complex.re h
      have h₁ := congrArg Complex.im h
      simp only [hℓ] at h₀ h₁
      refine PiLp.ext (Fin.forall_fin_two.2
        ⟨mul_left_cancel₀ hn.ne' ?_, mul_left_cancel₀ hn.ne' ?_⟩)
      · linear_combination d 0 * h₀ - d 1 * h₁
      · linear_combination d 1 * h₀ + d 0 * h₁
    have hHc : ContinuousOn H (halfSquare 1) :=
      ℓ.continuous.comp_continuousOn ((B.continuousOn_lift.mono hsub).sub continuousOn_const)
    have hHi : InjOn H (halfSquare 1) := fun v hv w hw h =>
      B.injOn_lift (hsub hv) (hsub hw) (sub_left_injective (hℓi h))
    have hbot : ∀ x ∈ Icc (-(1 : ℝ)) 1, (H (x, 0)).im = 0 := fun x _ => by
      simp only [H, hℓ, hq, ← hθe x]
      exact (sideDirection_cross k (θ x) (θ 0)).1
    have htop : ∀ v ∈ openHalfSquare (1 : ℝ), 0 < (H v).im := fun v hv => by
      simp only [H, hℓ, hq]
      exact (sideDirection_cross k (θ 0) (θ 0)).2 _ (B.lift_mem_sector hv.2.1).1
    obtain ⟨hls, hdet⟩ := B.contDiffAt_lift (z := (0, 1 / 4)) (by norm_num)
    set L := fderiv ℝ B.lift (0, 1 / 4)
    have hHd : HasFDerivAt H (ℓ.comp L) (0, 1 / 4) :=
      ℓ.hasFDerivAt.comp _ ((hls.differentiableAt (by simp)).hasFDerivAt.sub_const q)
    have hpos : 0 < planeDet (ℓ.comp L) := by
      have e : planeDet (ℓ.comp L) = (d 0 * d 0 + d 1 * d 1) *
          (L (1, 0) 0 * L (0, 1) 1 - L (0, 1) 0 * L (1, 0) 1) := by
        simp only [planeDet, ContinuousLinearMap.comp_apply, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, hℓ]
        ring
      rw [e]
      exact mul_pos hn hdet
    have hlt := (re_lt_iff_planeDet_pos zero_lt_one hHc hHi hbot htop hHd hpos.ne').2 hpos
    simp only [H, hℓ, hq, ← hθe] at hlt
    have hlin : ∀ x, d 0 * (sidePath k x - sidePath k (θ 0)) 0 +
        d 1 * (sidePath k x - sidePath k (θ 0)) 1 = (d 0 * d 0 + d 1 * d 1) * (x - θ 0) :=
      fun x => by
        simp [d, sidePath, sideDirection]
        ring
    rw [hlin, hlin] at hlt
    have := hanti (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
    nlinarith
  refine ⟨θ, hθc, hmono, subset_antisymm (range_subset_iff.2 hθ) fun u hu => ?_,
    fun s => (hθe s).symm⟩
  have hmem := (T.face_side p.1 p.2).mapsTo (sidePath_image k ▸ mem_image_of_mem _ hu)
  rw [← B.range_line] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, sidePath_injective k (Eq.symm ?_)⟩
  rw [hθe s]
  refine B.eq_lift le_rfl ?_ hs.symm
  obtain ⟨h₀, h₁⟩ := hu
  refine ⟨stdTriangleSide_subset k (sidePath_image k ▸ mem_image_of_mem _ ⟨h₀, h₁⟩), ?_, ?_⟩ <;>
    simp only [k, stdTriangleCoord_sidePath] <;>
    generalize p.2 = k' <;> fin_cases k' <;> simp [Fin.add_def] <;> linarith

/-- The two ends of the lift go to the ends of the side. -/
lemma tendsto_lift :
    Tendsto B.lift (atBot ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (stdTriangleVertex p.2)) ∧
      Tendsto B.lift (atTop ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (stdTriangleVertex (p.2 + 1))) := by
  obtain ⟨θ, -, hθm, hθr, hθ⟩ := B.exists_lift_line
  set a := stdTriangleVertex p.2
  set b := stdTriangleVertex (p.2 + 1)
  have hab : a ≠ b := fun h => by
    have h₀ : sideDirection p.2 = 0 := sub_eq_zero.2 h.symm
    simpa [h₀] using sideDirection_normSq_pos p.2
  have key : ∀ {l : Filter ℝ} (u v : EuclideanSpace ℝ (Fin 2)), l.NeBot →
      (∀ A ∈ l, ∃ J ∈ l, J ⊆ A ∧ IsPreconnected J) →
      ({u, v} = ({a, b} : Set _)) → u ≠ v →
      (∃ m ∈ S.marked, Tendsto B.toFun (l ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 m)) →
      Tendsto (fun s => B.lift (s, 0)) l (𝓝 u) → Tendsto B.lift (l ×ˢ 𝓟 (Ici 0)) (𝓝 u) := by
    rintro l u v hne hconn huv hne' ⟨m, hm, hlim⟩ hline
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set r := min ε (dist u v / 2)
    have hr : 0 < r := lt_min hε (half_pos (dist_pos.2 hne'))
    set K := stdTriangleClosedSector p.2 \ (Metric.ball u r ∪ Metric.ball v r)
    have hK : IsCompact K := (isCompact_stdTriangleClosedSector _).diff
      (Metric.isOpen_ball.union Metric.isOpen_ball)
    have hKc : IsClosed (T.face p.1 '' K) :=
      (hK.image_of_continuousOn ((T.face_continuousOn _).mono fun w hw => hw.1.1)).isClosed
    have hmK : m ∉ T.face p.1 '' K := by
      rintro ⟨w, ⟨hw, hwn⟩, rfl⟩
      obtain ⟨j, rfl⟩ := (T.face_mem_marked_iff hw.1).1 hm
      have hmem : stdTriangleVertex j ∈ ({u, v} : Set _) := by
        rw [huv]
        rcases stdTriangleVertex_mem_closedSector hw with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      rcases hmem with h | h
      · exact hwn (.inl (h ▸ Metric.mem_ball_self hr))
      · exact hwn (.inr (h ▸ Metric.mem_ball_self hr))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.1 (hlim (hKc.isOpen_compl.mem_nhds hmK))
    rw [mem_principal] at hQ
    obtain ⟨J, hJ, hJP, hJc⟩ := hconn _
      (inter_mem hP (hline.eventually (Metric.ball_mem_nhds u hr)))
    have hin : B.lift '' (J ×ˢ Ici 0) ⊆ Metric.ball u r ∪ Metric.ball v r := by
      rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      by_contra hn
      exact hPQ (show z ∈ P ×ˢ Q from ⟨(hJP hz₁).1, hQ hz₂⟩)
        ⟨_, ⟨B.lift_mem_closedSector hz₂, hn⟩, B.face_lift hz₂⟩
    have hsub := ((hJc.prod isPreconnected_Ici).image _
      (B.continuousOn_lift.mono fun z hz => hz.2)).subset_left_of_subset_union Metric.isOpen_ball
      Metric.isOpen_ball (Metric.ball_disjoint_ball (by
        linarith [min_le_right ε (dist u v / 2)])) hin (by
        obtain ⟨s, hs⟩ := hne.nonempty_of_mem hJ
        exact ⟨_, ⟨(s, 0), ⟨hs, (le_refl (0 : ℝ) :)⟩, rfl⟩, (hJP hs).2⟩)
    filter_upwards [prod_mem_prod hJ (mem_principal_self _)] with z hz
    exact (Metric.mem_ball.1 (hsub (mem_image_of_mem _ hz))).trans_le (min_le_left _ _)
  have hsp : Continuous (sidePath p.2) := by unfold sidePath; fun_prop
  refine ⟨key a b atBot_neBot ?_ rfl hab B.tendsto_left ?_,
    key b a atTop_neBot ?_ (pair_comm _ _) hab.symm B.tendsto_right ?_⟩
  · intro A hA
    obtain ⟨m, hm⟩ := mem_atBot_sets.1 hA
    exact ⟨Iic m, Iic_mem_atBot m, fun s hs => hm s hs, isPreconnected_Iic⟩
  · simp only [hθ]
    have h0 : sidePath p.2 0 = a := by simp [sidePath, a]
    exact h0 ▸ (hsp.tendsto 0).comp
      (tendsto_atBot_isGLB hθm.monotone (hθr.symm ▸ isGLB_Ioo zero_lt_one))
  · intro A hA
    obtain ⟨m, hm⟩ := mem_atTop_sets.1 hA
    exact ⟨Ici m, Ici_mem_atTop m, fun s hs => hm s hs, isPreconnected_Ici⟩
  · simp only [hθ]
    have h1 : sidePath p.2 1 = b := by simp [sidePath, b]
    exact h1 ▸ (hsp.tendsto 1).comp
      (tendsto_atTop_isLUB hθm.monotone (hθr.symm ▸ isLUB_Ioo zero_lt_one))

/-- The ends of the half plane shrink to the ends of the edge, as they follow along the side. -/
lemma tendsto_face :
    Tendsto B.toFun (atBot ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (T.face p.1 (stdTriangleVertex p.2))) ∧
      Tendsto B.toFun (atTop ×ˢ 𝓟 (Ici (0 : ℝ)))
        (𝓝 (T.face p.1 (stdTriangleVertex (p.2 + 1)))) := by
  have key : ∀ {l : Filter ℝ} {j : Fin 3},
      Tendsto B.lift (l ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (stdTriangleVertex j)) →
      Tendsto B.toFun (l ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (T.face p.1 (stdTriangleVertex j))) := by
    intro l j h
    have hmem : ∀ᶠ z in l ×ˢ 𝓟 (Ici (0 : ℝ)), (0 : ℝ) ≤ z.2 :=
      tendsto_snd.eventually (eventually_principal.2 fun _ => id)
    refine (((T.face_continuousOn p.1) _ (show stdTriangleVertex j ∈ stdTriangle by
      simpa [sidePath] using sidePath_mem_stdTriangle j (left_mem_Icc.2 zero_le_one))).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨h, hmem.mono fun z hz => (B.lift_mem_closedSector hz).1⟩)).congr' ?_
    exact hmem.mono fun z hz => B.face_lift hz
  exact ⟨key B.tendsto_lift.1, key B.tendsto_lift.2⟩

end HalfBand

end IdealTriangulation

end Canon

end
