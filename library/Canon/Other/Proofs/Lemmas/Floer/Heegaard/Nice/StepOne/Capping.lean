import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Frame
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Spheres
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The surface cut along the alpha circles and capped

If a closed surface of genus `g` carries `m` disjoint alpha circles and `k` base points with
`m + 1 = g + k`, one in each part off the circles, then cutting along the circles and capping the
two sides of each gives spheres.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SphereFilling`: such a union of spheres.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.nonempty_sphereFilling`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The bands along the circles of one family can be narrowed to be disjoint. -/
theorem exists_narrow_bands (a : Bool) : ∃ ε : ℝ, 0 < ε ∧
    Pairwise (Disjoint on fun i => range fun q : ℝ × ℝ =>
      F.band a i (q.1, ε * Real.arctan q.2)) := by
  set P : Set ((ℝ × ℝ) × ℝ × ℝ) :=
    ⋂ p : {p : Fin m × Fin m // p.1 ≠ p.2}, {q | F.band a p.1.1 q.1 ≠ F.band a p.1.2 q.2}
  have hP : IsOpen P := isOpen_iInter_of_finite fun p =>
    isOpen_ne_fun ((F.continuous_band a _).comp continuous_fst)
      ((F.continuous_band a _).comp continuous_snd)
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hsub : K ×ˢ K ⊆ P := by
    rintro ⟨⟨t, w⟩, t', w'⟩ ⟨⟨-, rfl : w = 0⟩, -, rfl : w' = 0⟩
    refine mem_iInter.2 fun p h => p.2 (F.eq_of_core_eq h).1
  obtain ⟨δ, hδ, hth⟩ := (hK.prod hK).exists_thickening_subset_open hP hsub
  refine ⟨δ / 2, half_pos hδ, fun i j hij => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  set y := fun s : ℝ => δ / 2 * Real.arctan s
  have hy : ∀ s, |y s| < δ := fun s => by
    have h : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]⟩
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    calc δ / 2 * |Real.arctan s| < δ / 2 * 2 := mul_lt_mul_of_pos_left h (half_pos hδ)
      _ = δ := by ring
  have hmem : ((Int.fract q.1, y q.2), (Int.fract q'.1, y q'.2)) ∈ thickening δ (K ×ˢ K) := by
    refine mem_thickening_iff.2 ⟨((Int.fract q.1, 0), (Int.fract q'.1, 0)),
      ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩,
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩⟩, ?_⟩
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨hδ, hy _⟩, hδ, hy _⟩
  refine mem_iInter.1 (hth hmem) ⟨(i, j), hij⟩ ?_
  show F.band a i (Int.fract q.1, y q.2) = F.band a j (Int.fract q'.1, y q'.2)
  rw [← F.band_add_int a i _ _ ⌊q.1⌋, Int.fract_add_floor, ← F.band_add_int a j _ _ ⌊q'.1⌋,
    Int.fract_add_floor]
  exact hq'.symm

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- A union of spheres which off finitely many centres, one for each side of each alpha circle, is
the surface off the alpha circles, the sides running into their centres. -/
structure SphereFilling where
  /-- The union of spheres. -/
  surface : ClosedOrientedManifold 2
  /-- The map to it. -/
  toFun : S → surface.carrier
  /-- The map back. -/
  invFun : surface.carrier → S
  /-- The centre of a side of an alpha circle. -/
  centre : Fin m × Bool → surface.carrier
  continuousOn_toFun : ContinuousOn toFun H.alphaUnionᶜ
  continuousOn_invFun : ContinuousOn invFun (range centre)ᶜ
  mapsTo_toFun : MapsTo toFun H.alphaUnionᶜ (range centre)ᶜ
  mapsTo_invFun : MapsTo invFun (range centre)ᶜ H.alphaUnionᶜ
  leftInvOn : LeftInvOn invFun toFun H.alphaUnionᶜ
  rightInvOn : RightInvOn invFun toFun (range centre)ᶜ
  tendsto_band : ∀ i b, Tendsto (fun q : ℝ × ℝ => toFun (F.band true i (q.1, sgn b * q.2)))
    (⊤ ×ˢ 𝓝[>] 0) (𝓝 (centre (i, b)))
  /-- A point near a centre comes from near that side of the circle. -/
  exists_band_of_near : ∀ i b (δ : ℝ), 0 < δ → ∀ᶠ y in 𝓝 (centre (i, b)), y ≠ centre (i, b) →
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) δ, F.band true i (t, sgn b * w) ∉ H.alphaUnion ∧
      toFun (F.band true i (t, sgn b * w)) = y
  nonempty_sphere : ∀ y : surface.carrier, Nonempty
    (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable [CompactSpace S]

/-- Cutting along the alpha circles and capping gives spheres. -/
theorem nonempty_sphereFilling {g : ℕ} (hS : IsSurfaceOfType g 0 S) (hmk : m + 1 = g + k)
    (hbase : ∀ z ∉ H.alphaUnion, ∃ i, H.base i ∈ connectedComponentIn H.alphaUnionᶜ z) :
    Nonempty F.SphereFilling := by
  classical
  obtain ⟨ε, hε, hdis⟩ := F.exists_narrow_bands true
  let S₀ : ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have hφd : ∀ s, deriv (fun s => ε * Real.arctan s) s ≠ 0 := fun s => by
    rw [((Real.hasDerivAt_arctan s).const_mul ε).deriv]
    positivity
  have hinj : Injective fun s => ε * Real.arctan s := fun x y h =>
    Real.arctan_strictMono.injective (mul_left_cancel₀ hε.ne' h)
  let e : Fin m → ℝ × ℝ → S₀.carrier := fun i q => F.band true i (q.1, ε * Real.arctan q.2)
  have he : ∀ i, IsAnnularBand (𝓡 2) (e i) := fun i =>
    (F.isOrientedBand true i).1.comp_height (contDiff_const.mul Real.contDiff_arctan) hinj hφd
  obtain ⟨C⟩ := nonempty_bandCapping e he hdis
  have hcore : coreCompl e = H.alphaUnionᶜ := by
    ext z
    simp only [coreCompl, mem_ofPred_eq, e, Real.arctan_zero, mul_zero, mem_compl_iff]
    refine ⟨fun h hz => ?_, fun h i t ht => h (ht ▸ F.core_mem_circleUnion true i t)⟩
    obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := true) hz
    exact h i t ht
  have hside : ∀ b, coreSide b = sgn b := fun b => by cases b <;> rfl
  set Z := range fun p => C.disc p 0
  have hband : ∀ i b t r, 0 < r → C.toFun (F.band true i (t, sgn b * (ε * Real.arctan r))) =
      C.disc (i, b) (turnPolar (t, r)) := fun i b t r hr => by
    have h := C.toFun_band i b (t, coreSide b * r) (by
      rw [← mul_assoc, coreSide_mul_self, one_mul]; exact hr)
    rw [← mul_assoc, coreSide_mul_self, one_mul] at h
    rw [← h, hside]
    cases b <;> simp [e, Real.arctan_neg]
  -- the components
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have hcard : Nat.card (ConnectedComponents C.surface.carrier) ≤ k := by
    have hsurj : Surjective fun i : Fin k => ConnectedComponents.mk (C.toFun (H.base i)) := by
      intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y', hy'Z, hy'⟩ : ∃ y', y' ∉ Z ∧ y' ∈ connectedComponent y := by
        obtain ⟨y', h1, h2⟩ := (dense_compl_finset_surface
          (Finset.univ.image fun p => C.disc p 0)).inter_open_nonempty _
            isOpen_connectedComponent ⟨y, mem_connectedComponent⟩
        exact ⟨y', by simpa [Z] using h2, h1⟩
      have hx : C.invFun y' ∈ H.alphaUnionᶜ := hcore ▸ C.mapsTo_invFun hy'Z
      obtain ⟨i, hi⟩ := hbase _ hx
      refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      have hP := isPreconnected_connectedComponentIn.image C.toFun
        (C.contMDiffOn_toFun.continuousOn.mono
          ((connectedComponentIn_subset H.alphaUnionᶜ (C.invFun y')).trans hcore.ge))
      rw [connectedComponent_eq hy']
      exact hP.subset_connectedComponent
        ⟨_, mem_connectedComponentIn hx, C.rightInvOn hy'Z⟩ ⟨_, hi, rfl⟩
    simpa using Nat.card_le_card_of_surjective _ hsurj
  have hχS : HasEulerChar S₀.carrier (2 - 2 * (g : ℤ)) := by
    have h := (hS.hasEulerChar_compl ∅).of_homeomorph
      ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ S))
    simpa using h
  have hχ := C.hasEulerChar _ hχS
  refine ⟨{
    surface := C.surface
    toFun := C.toFun
    invFun := C.invFun
    centre := fun p => C.disc p 0
    continuousOn_toFun := hcore ▸ C.contMDiffOn_toFun.continuousOn
    continuousOn_invFun := C.contMDiffOn_invFun.continuousOn
    mapsTo_toFun := hcore ▸ C.mapsTo_toFun
    mapsTo_invFun := hcore ▸ C.mapsTo_invFun
    leftInvOn := hcore ▸ C.leftInvOn
    rightInvOn := C.rightInvOn
    tendsto_band := fun i b => ?_
    exists_band_of_near := fun i b δ hδ => ?_
    nonempty_sphere := C.surface.nonempty_homeomorph_sphere_connectedComponent hχ (by omega) }⟩
  · have hr : Tendsto (fun q : ℝ × ℝ => ‖turnPolar (q.1, Real.tan (q.2 / ε))‖)
        (⊤ ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun w : ℝ => |Real.tan (w / ε)|) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℝ => |Real.tan (w / ε)|) 0 :=
          ((Real.continuousAt_tan.2 (by simp)).comp (continuousAt_id.div_const ε)).abs
        simpa [ContinuousAt] using hc
      simp only [norm_turnPolar]
      exact (h0.mono_left nhdsWithin_le_nhds).comp tendsto_snd
    refine (((C.isLocalDiffeomorph_disc (i, b)).contMDiff.continuous.tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.2 hr)).congr' ?_
    have hev : ∀ᶠ q : ℝ × ℝ in ⊤ ×ˢ 𝓝[>] 0, q.2 ∈ Ioo 0 ε :=
      tendsto_snd (Ioo_mem_nhdsGT hε)
    filter_upwards [hev] with q ⟨h0, hε'⟩
    have h1 : q.2 / ε < Real.pi / 2 := by
      rw [div_lt_iff₀ hε]
      nlinarith [Real.two_le_pi]
    have h2 : 0 < q.2 / ε := div_pos h0 hε
    have := hband i b q.1 _ (Real.tan_pos_of_pos_of_lt_pi_div_two h2 h1)
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) h1, mul_div_cancel₀ _ hε.ne'] at this
    exact this.symm
  · have hball : C.disc (i, b) '' Metric.ball 0 (Real.tan (min (δ / ε) 1)) ∈
        𝓝 (C.disc (i, b) 0) :=
      (C.isLocalDiffeomorph_disc (i, b)).isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0
        (Real.tan_pos_of_pos_of_lt_pi_div_two (lt_min (div_pos hδ hε) one_pos)
          ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))))
    filter_upwards [hball] with y ⟨v, hv, hvy⟩ hne
    have hv0 : v ≠ 0 := fun h => hne (by rw [← hvy, h])
    rw [mem_ball_zero_iff] at hv
    set r := ‖v‖
    set t := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi)
    refine ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ε * Real.arctan r,
      ⟨by have := norm_pos_iff.2 hv0; positivity, ?_⟩, ?_, ?_⟩
    · have hlt : Real.arctan r < min (δ / ε) 1 := by
        rw [← Real.arctan_tan (x := min (δ / ε) 1)
          (by linarith [Real.pi_pos, lt_min (div_pos hδ hε) one_pos])
          ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))]
        exact Real.arctan_strictMono hv
      calc ε * Real.arctan r < ε * (δ / ε) :=
            mul_lt_mul_of_pos_left (hlt.trans_le (min_le_left _ _)) hε
        _ = δ := by field_simp
    · have h := apply_mem_coreCompl he hdis i (q := (Int.fract t, sgn b * r))
        (mul_ne_zero (by cases b <;> simp) (norm_pos_iff.2 hv0).ne')
      rw [hcore] at h
      cases b <;> simpa [e, Real.arctan_neg, r] using h
    · rw [← F.band_add_int true i _ _ ⌊t⌋, Int.fract_add_floor,
        hband i b t r (norm_pos_iff.2 hv0), turnPolar_arg, hvy]

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
