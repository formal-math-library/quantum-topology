import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Lift
import Canon.Other.Proofs.Skein.QuantumTrace.NormalPosition

/-!
# Curves read in a band along an edge

The inverse of a band along a side is smooth on the band. A curve crosses the edge transversally
where, read in the band, its height above the middle line vanishes with non-zero derivative.

## Main declarations

* `Canon.IdealTriangulation.SideBand.coord`
* `Canon.IdealTriangulation.SideBand.crossesTransversally_iff`
* `Canon.IdealTriangulation.SideBand.toPunctured`: the band in the punctured surface.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation.SideBand

variable {S : MarkedSurface} {T : IdealTriangulation S} {p : Fin T.numFaces × Fin 3}
  (B : T.SideBand p)

/-- The differential of a band is injective. -/
lemma injective_mfderiv (z : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun z) := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun z
  obtain ⟨k, -, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (B.toFun z)
  have hpos := (hiff _ _).1 (B.isPositiveFrame z)
  change 0 < k * (D (1, 0) 0 * D (0, 1) 1 - D (0, 1) 0 * D (1, 0) 1) at hpos
  set X := D (1, 0)
  set Y := D (0, 1)
  have hdet : X 0 * Y 1 - Y 0 * X 1 ≠ 0 := fun h => by simp [h] at hpos
  have hexp : ∀ v : ℝ × ℝ, D v = v.1 • X + v.2 • Y := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  intro v w h
  change D v = D w at h
  rw [hexp v, hexp w] at h
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₀ h₁
  refine Prod.ext (mul_left_cancel₀ hdet ?_) (mul_left_cancel₀ hdet ?_)
  · linear_combination (Y 1) * h₀ - (Y 0) * h₁
  · linear_combination (X 0) * h₁ - (X 1) * h₀

/-- The coordinates of a point in the band. -/
def coord : S.carrier → ℝ × ℝ := invFun B.toFun

/-- The coordinates of an image point. -/
@[simp] lemma coord_toFun (z : ℝ × ℝ) : B.coord (B.toFun z) = z :=
  leftInverse_invFun B.isOpenEmbedding.injective z

/-- A point of the band has its coordinates. -/
lemma toFun_coord {x : S.carrier} (hx : x ∈ range B.toFun) : B.toFun (B.coord x) = x :=
  invFun_eq hx

/-- The coordinates are smooth on the band. -/
lemma contMDiffAt_coord {x : S.carrier} (hx : x ∈ range B.toFun) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ B.coord x := by
  obtain ⟨z, rfl⟩ := hx
  refine MarkedSurface.contMDiffAt_of_rightInverse (by simp) (B.contMDiff z)
    (B.injective_mfderiv z) ?_ (B.coord_toFun z) ?_
  · set P := B.isOpenEmbedding.toOpenPartialHomeomorph B.toFun
    have h : ContinuousAt P.symm (B.toFun z) := P.continuousAt_symm (by simp [P])
    refine h.congr ?_
    filter_upwards [B.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self z)] with y ⟨w, hw⟩
    subst hw
    rw [coord_toFun]
    exact B.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  · filter_upwards [B.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self z)] with y hy
    exact B.toFun_coord hy

/-- The band meets its edge along the middle line. -/
lemma mem_inner_iff (z : ℝ × ℝ) :
    B.toFun z ∈ (T.edge (T.side p.1 p.2)).inner ↔ z.2 = 0 := by
  rw [← B.range_line]
  constructor
  · rintro ⟨s, hs⟩
    rw [← B.isOpenEmbedding.injective hs]
  · intro h
    exact ⟨z.1, by rw [← h]⟩

/-- A band meets no other edge. -/
lemma eq_of_mem_inner {z : ℝ × ℝ} {e : Fin T.numEdges}
    (h : B.toFun z ∈ (T.edge e).inner) : e = T.side p.1 p.2 := by
  by_contra hne
  rcases B.range_subset_edgeStar (mem_range_self z) with hin | hsec
  · exact disjoint_left.1 (T.edge_disjoint hne) h hin
  · simp only [mem_iUnion] at hsec
    obtain ⟨q, -, w, hw, hwx⟩ := hsec
    exact disjoint_left.1 (T.edge_face_disjoint e q.1) h ⟨w, hw.1, hwx⟩

/-- A point of a band in the sector of its side is in its upper half. -/
lemma zero_lt_snd_of_mem_sector {z : ℝ × ℝ}
    (h : B.toFun z ∈ T.face p.1 '' stdTriangleSector p.2) : 0 < z.2 := by
  rcases lt_trichotomy z.2 0 with hz | hz | hz
  · obtain ⟨q, hq, -, hqz⟩ := B.lower z hz
    exact absurd (T.eq_of_mem_image_sector hqz h) hq
  · obtain ⟨w, hw, he⟩ := h
    exact absurd ⟨w, hw.1, he⟩
      (disjoint_left.1 (T.edge_face_disjoint _ p.1) ((B.mem_inner_iff z).2 hz))
  · exact hz

/-- A point of a band in the sector of another side is in its lower half. -/
lemma snd_neg_of_mem_sector {z : ℝ × ℝ} {q : Fin T.numFaces × Fin 3} (hq : q ≠ p)
    (h : B.toFun z ∈ T.face q.1 '' stdTriangleSector q.2) : z.2 < 0 := by
  rcases lt_trichotomy z.2 0 with hz | hz | hz
  · exact hz
  · obtain ⟨w, hw, he⟩ := h
    exact absurd ⟨w, hw.1, he⟩
      (disjoint_left.1 (T.edge_face_disjoint _ q.1) ((B.mem_inner_iff z).2 hz))
  · exact absurd (T.eq_of_mem_image_sector h (B.upper z hz)) hq

/-- Near a time at which it is in the band, a curve is the image of its coordinates. -/
lemma eventually_toFun_coord {γ : ℝ → S.carrier} {t : ℝ} (hγ : ContinuousAt γ t)
    (ht : γ t ∈ range B.toFun) : ∀ᶠ u in 𝓝 t, B.toFun (B.coord (γ u)) = γ u :=
  (hγ.eventually_mem (B.isOpenEmbedding.isOpen_range.mem_nhds ht)).mono fun _ => B.toFun_coord

/-- The velocity of a curve in the band. -/
lemma curveVelocity_eq {γ : ℝ → S.carrier} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 γ t)
    (ht : γ t ∈ range B.toFun) :
    (curveVelocity (𝓡∂ 2) γ t : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun (B.coord (γ t)) (deriv (B.coord ∘ γ) t) := by
  have hd : DifferentiableAt ℝ (B.coord ∘ γ) t :=
    ((((B.contMDiffAt_coord ht).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (B.toFun ∘ (B.coord ∘ γ)) t
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun (B.coord (γ t))).comp (fderiv ℝ (B.coord ∘ γ) t)) :=
    ((B.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hd.hasFDerivAt.hasMFDerivAt
  have h2 := h1.congr_of_eventuallyEq
    ((B.eventually_toFun_coord hγ.continuousAt ht).mono fun _ h => h.symm)
  rw [curveVelocity, h2.mfderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun (B.coord (γ t)) (fderiv ℝ (B.coord ∘ γ) t 1) = _
  rw [fderiv_apply_one_eq_deriv]
  rfl

/-- A curve crosses the edge of a band transversally where, read in the band, it meets the middle
line with a velocity off the line. -/
theorem crossesTransversally_iff {γ : ℝ → S.carrier} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 γ t) (ht : γ t ∈ range B.toFun) :
    T.CrossesTransversally γ t (T.side p.1 p.2) ↔
      (B.coord (γ t)).2 = 0 ∧ (deriv (B.coord ∘ γ) t).2 ≠ 0 := by
  set a := T.edge (T.side p.1 p.2)
  set z := B.coord (γ t)
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun z
  set v : ℝ × ℝ := deriv (B.coord ∘ γ) t
  have hz : B.toFun z = γ t := B.toFun_coord ht
  have hv : (curveVelocity (𝓡∂ 2) γ t : EuclideanSpace ℝ (Fin 2)) = D v :=
    B.curveVelocity_eq hγ ht
  -- the edge read in the band
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, a s = γ t → ∃ c ≠ (0 : ℝ),
      (curveVelocity (𝓡∂ 2) a.toFun s : EuclideanSpace ℝ (Fin 2)) = D (c, 0) := by
    intro s hs he
    have ha : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 a.toFun s :=
      (a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
    have hm : a s ∈ range B.toFun := ⟨z, hz.trans he.symm⟩
    set w : ℝ × ℝ := deriv (B.coord ∘ a.toFun) s
    have hw : (curveVelocity (𝓡∂ 2) a.toFun s : EuclideanSpace ℝ (Fin 2)) = D w := by
      rw [B.curveVelocity_eq ha hm, he]
      rfl
    have hw2 : w.2 = 0 := by
      have hd : DifferentiableAt ℝ (B.coord ∘ a.toFun) s :=
        ((((B.contMDiffAt_coord hm).of_le (by simp)).comp s ha).contDiffAt).differentiableAt
          (by simp)
      have h1 : HasDerivAt (fun u => (B.coord (a u)).2) w.2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
      refine h1.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_Ioo.mem_nhds hs, B.eventually_toFun_coord ha.continuousAt hm]
        with u hu hu'
      exact (B.mem_inner_iff _).1 (hu'.symm ▸ mem_image_of_mem _ hu)
    refine ⟨w.1, fun h0 => a.immersion s hs ?_, ?_⟩
    · show (curveVelocity (𝓡∂ 2) a.toFun s : EuclideanSpace ℝ (Fin 2)) = 0
      rw [hw, show w = 0 from Prod.ext h0 hw2, map_zero]
      rfl
    · rw [hw, show w = (w.1, 0) from Prod.ext rfl hw2]
  constructor
  · rintro ⟨s, hs, he, hli⟩
    have h0 : z.2 = 0 := (B.mem_inner_iff z).1 (hz ▸ ⟨s, hs, he⟩)
    obtain ⟨c, hc, hca⟩ := key s hs he
    refine ⟨h0, fun hv2 => ?_⟩
    rw [hca, hv] at hli
    have hli' : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2)) ![D (c, 0), D v] := hli
    have h := LinearIndependent.pair_iff.1 hli' v.1 (-c) (by
      rw [← map_smul, ← map_smul, ← map_add]
      rw [show v.1 • ((c, 0) : ℝ × ℝ) + (-c) • v = 0 from Prod.ext (by simp; ring) (by simp [hv2])]
      exact map_zero D)
    exact hc (neg_eq_zero.1 h.2)
  · rintro ⟨h0, h2⟩
    obtain ⟨s, hs, he⟩ := (B.mem_inner_iff z).2 h0
    refine ⟨s, hs, he.trans hz, ?_⟩
    obtain ⟨c, hc, hca⟩ := key s hs (he.trans hz)
    rw [hca, hv]
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2)) ![D (c, 0), D v]
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h' : x • ((c, 0) : ℝ × ℝ) + y • v = 0 :=
      B.injective_mfderiv z (show D _ = D 0 by
        rw [map_add, map_smul, map_smul, map_zero]; exact hxy)
    have hy : y = 0 := by simpa [h2] using congrArg Prod.snd h'
    exact ⟨by simpa [hy, hc] using congrArg Prod.fst h', hy⟩

/-- The band as a map to the punctured surface. -/
def toPunctured (z : ℝ × ℝ) : S.punctured := ⟨B.toFun z, B.notMem_marked z⟩

/-- The band is smooth as a map to the punctured surface. -/
lemma contMDiff_toPunctured : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ B.toPunctured :=
  fun z => (ContMDiffAt.subtypeVal_comp_iff _ _ z).1 (B.contMDiff z)

/-- The band is an open embedding into the punctured surface. -/
lemma isOpenEmbedding_toPunctured : IsOpenEmbedding B.toPunctured :=
  .of_comp _ S.punctured.isOpen.isOpenEmbedding_subtypeVal B.isOpenEmbedding

/-- The differential of the band into the punctured surface is bijective. -/
lemma bijective_mfderiv_toPunctured (z : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toPunctured z) := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toPunctured z
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toPunctured z :=
    (B.contMDiff_toPunctured z).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier)
      (B.toPunctured z) := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hD : Injective D := fun v w h => B.injective_mfderiv z (by
    rw [show B.toFun = Subtype.val ∘ B.toPunctured from rfl, mfderiv_comp z hv hd]
    exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier)
      (B.toPunctured z)) h)
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp)).1 hD⟩

end Canon.IdealTriangulation.SideBand

end
