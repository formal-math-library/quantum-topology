import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools

/-!
# Periodic coordinates on a surface with a pants decomposition of one curve

The single region of such a decomposition is an open annulus whose two ends go onto the two sides
of the curve. Motions supported in a band about the curve make the chart linear in the band at
both ends, so the surface has coordinates of period one in both variables in which the band is the
strip about the axis: it is a torus.

## Main definitions

* `Canon.IsTorusChart K`: coordinates of period one in both variables.

## Main results

* `Canon.SimpleDiagram.IsPantsDecomposition.exists_torusChart`: coordinates standard in a band.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Coordinates of period one in both variables: a surjective local diffeomorphism of the plane
onto the surface which identifies exactly the points that differ by integers. -/
structure IsTorusChart (K : ℝ × ℝ → F) : Prop where
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ K
  /-- The differentials are bijective. -/
  bijective_mfderiv : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K q)
  /-- The first period. -/
  periodic_fst : ∀ x u, K (x + 1, u) = K (x, u)
  /-- The second period. -/
  periodic_snd : ∀ x u, K (x, u + 1) = K (x, u)
  /-- There are no other identifications. -/
  injective_mod : ∀ p q, K p = K q → ∃ m n : ℤ, q = (p.1 + m, p.2 + n)
  /-- The coordinates reach every point. -/
  surjective : Surjective K

/-- Polar coordinates are regular off the origin. -/
lemma bijective_fderiv_turnPolar {q : ℝ × ℝ} (hq : 0 < q.2) :
    Bijective (fderiv ℝ turnPolar q) := by
  have hv : turnPolar q ≠ 0 := fun h => by
    simpa [norm_turnPolar, hq.ne'] using congrArg (‖·‖) h
  obtain ⟨L, hL, hev⟩ := exists_polar_branch hv
  obtain ⟨hp, he⟩ := hev.self_of_nhds
  obtain ⟨h2, m, h1⟩ := turnPolar_eq hp hq he
  have hq' : q = L (turnPolar q) + ((m : ℝ), 0) := Prod.ext (by simp [h1]) (by simp [h2])
  have hper : (fun p => turnPolar (p + ((m : ℝ), 0))) = turnPolar := funext fun p => by
    simp only [turnPolar, Prod.fst_add, Prod.snd_add, add_zero]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  have hsame : fderiv ℝ turnPolar q = fderiv ℝ turnPolar (L (turnPolar q)) := by
    conv_lhs => rw [hq']
    rw [← fderiv_comp_add_right, hper]
  have hsur : Surjective (fderiv ℝ turnPolar q) := by
    have hc := ((contDiff_turnPolar.differentiable (by simp) (L (turnPolar q))).hasFDerivAt.comp
      (turnPolar q) (hL.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (hev.mono fun w hw => hw.2.symm)
    have hid := hc.unique (hasFDerivAt_id _)
    rw [hsame]
    exact fun w => ⟨fderiv ℝ L (turnPolar q) w, by rw [← ContinuousLinearMap.comp_apply, hid]; rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hsur, hsur⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

namespace TorusChart

/-- A chart of the open annulus off the curve `γ`, read on the closed strip of heights from `0` to
`1`, whose edges go onto the curve. -/
structure AnnulusMap (γ : SimpleClosedCurve (𝓡 2) F) where
  /-- The map. -/
  toFun : ℝ × ℝ → F
  eventually_contMDiffAt : ∀ q : ℝ × ℝ, q.2 ∈ Icc 0 1 →
    ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ toFun p
  bijective_mfderiv : ∀ q : ℝ × ℝ, q.2 ∈ Icc 0 1 →
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) toFun q)
  periodic : ∀ x u, toFun (x + 1, u) = toFun (x, u)
  injective_mod : ∀ p q : ℝ × ℝ, p.2 ∈ Ioo 0 1 → q.2 ∈ Ioo 0 1 → toFun p = toFun q →
    p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m
  injective_edge : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ x y, toFun (x, a) = toFun (y, a) →
    ∃ m : ℤ, y = x + m
  image_Ioo : toFun '' (univ ×ˢ Ioo 0 1) = γ.rangeᶜ
  range_edge : ∀ a : ℝ, a = 0 ∨ a = 1 → (range fun x => toFun (x, a)) = γ.range

variable {γ : SimpleClosedCurve (𝓡 2) F} (T : AnnulusMap γ)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The chart is smooth on the closed strip. -/
lemma AnnulusMap.contMDiffAt {q : ℝ × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T.toFun q :=
  (T.eventually_contMDiffAt q hq).self_of_nhds

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The lines strictly between the edges miss the curve. -/
lemma AnnulusMap.notMem {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1) : T.toFun q ∉ γ.range := fun h =>
  T.image_Ioo.le ⟨q, ⟨trivial, hq⟩, rfl⟩ h

/-- A motion supported near the curve makes an edge of the chart linear in a band. -/
lemma AnnulusMap.exists_straighten {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    (hcore : ∀ t, b (t, 0) = γ t) {a : ℝ} (ha : a = 0 ∨ a = 1) {V : Set F} (hV : IsOpen V)
    (hγV : γ.range ⊆ V) :
    ∃ g σ τ, (σ = (1 : ℝ) ∨ σ = -1) ∧ (τ = (1 : ℝ) ∨ τ = -1) ∧
      IsIsotopicToIdIn (𝓡 2) V g ∧ g '' γ.range = γ.range ∧
      ∃ ε > 0, ∀ x v, |v| < ε → g (T.toFun (x, a + v)) = b (σ * x, τ * v) := by
  have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
  -- the smooth locus of the chart contains a strip about the edge
  set W : Set (ℝ × ℝ) := {q | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T.toFun q}
  have hW : ∀ x, W ∈ 𝓝 (x, a) := fun x => T.eventually_contMDiffAt (x, a) haI
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := a))
    (isOpen_interior (s := W)) (by
      rintro ⟨x, c⟩ ⟨-, rfl : c = a⟩
      exact mem_interior_iff_mem_nhds.2 (hW x))
  obtain ⟨w₀, hw₀, hball⟩ := Metric.isOpen_iff.1 hv a (hv0 rfl)
  set f : ℝ × ℝ → F := fun q => T.toFun (q.1, a + q.2)
  have hshift : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, a + q.2) :=
    (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contMDiff
  have hfper : ∀ x s, f (x + 1, s) = f (x, s) := fun x s => T.periodic x (a + s)
  have hfs : ∀ q ∈ strip w₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f q := by
    intro q hq
    have hfr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T.toFun (Int.fract q.1, a + q.2) :=
      interior_subset (huv ⟨hu ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact hq)⟩)
    have htr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × ℝ => (p.1 - ⌊q.1⌋, a + p.2)) q :=
      ((contDiff_fst.sub contDiff_const).prodMk
        (contDiff_const.add contDiff_snd)).contMDiff.contMDiffAt
    refine (ContMDiffAt.comp q hfr htr).congr_of_eventuallyEq (.of_forall fun p => ?_)
    show T.toFun (p.1, a + p.2) = T.toFun (p.1 - ⌊q.1⌋, a + p.2)
    rw [← apply_add_int_of_periodic T.periodic (p.1 - ⌊q.1⌋) (a + p.2) ⌊q.1⌋, sub_add_cancel]
  obtain ⟨w, hw, -, hband⟩ := exists_isBandOn_of_core (E := EuclideanSpace ℝ (Fin 2)) hw₀ hfper
    hfs (fun x y h => T.injective_edge a ha x y (by simpa [f] using h)) fun x => by
      rw [show f = T.toFun ∘ fun q : ℝ × ℝ => (q.1, a + q.2) from rfl,
        mfderiv_comp (x, (0 : ℝ)) (by
          simpa using (T.contMDiffAt (q := (x, a)) haI).mdifferentiableAt (by simp))
          (hshift.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv (f := fun q : ℝ × ℝ => (q.1, a + q.2)),
        show fderiv ℝ (fun q : ℝ × ℝ => (q.1, a + q.2)) (x, 0) =
            ContinuousLinearMap.id ℝ (ℝ × ℝ) from
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))).prodMk
            (hasFDerivAt_snd.const_add a)).fderiv.trans
            (ContinuousLinearMap.ext fun _ => rfl),
        add_zero]
      exact (T.bijective_mfderiv (x, a) haI).comp bijective_id
  have hbw : IsBandOn (EuclideanSpace ℝ (Fin 2)) b w :=
    { pos := hw
      contMDiffAt := fun q _ => hb.contMDiff q
      periodic := hb.periodic
      injective_mod := fun p _ q _ h => hb.injective_mod p q h
      bijective_mfderiv := fun q _ => hb.bijective_mfderiv q }
  obtain ⟨he, -⟩ := hband.isBand_squeezeLine
  obtain ⟨he', -⟩ := hbw.isBand_squeezeLine
  have hsq : squeezeLine w 0 = 0 := by simp [squeezeLine]
  have hedge : range (fun x : ℝ => f (x, 0)) = γ.range := by
    rw [← T.range_edge a ha]
    simp [f]
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hgε⟩ := he.exists_isIsotopicToIdIn_linear he'
    (by
      simp only [hsq, hedge, hcore]
      rfl) hV fun x => hγV ⟨x, by simp [hsq, hcore]⟩
  have hodd : ∀ s, squeezeLine w (τ * s) = τ * squeezeLine w s := fun s => by
    rcases hτ with rfl | rfl <;> simp [squeezeLine]
  have hσsurj : ∀ y : ℝ, σ * (σ * y) = y := fun y => by rcases hσ with rfl | rfl <;> simp
  refine ⟨g, σ, τ, hσ, hτ, hg, ?_, squeezeLine w ε, ?_, fun x v hv => ?_⟩
  · refine subset_antisymm ?_ ?_
    · rw [← hedge]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have := hgε (x, 0) (by simpa using hε)
      simp only [hsq, mul_zero] at this
      rw [hedge]
      exact ⟨σ * x, by simp only [this, hcore]⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨f (σ * t, 0), hedge.le ⟨_, rfl⟩, ?_⟩
      have := hgε (σ * t, 0) (by simpa using hε)
      simpa [hsq, hσsurj, hcore] using this
  · exact mul_pos (mul_pos hw (by positivity)) (Real.arctan_pos.2 hε)
  · have hlt : |v| < w := hv.trans_le ((le_abs_self _).trans (abs_squeezeLine_lt hw ε).le)
    set s := Real.tan (v * Real.pi / (2 * w))
    have hs : squeezeLine w s = v := squeezeLine_tan hw hlt
    have hse : |s| < ε := by
      have hk : 0 < w * (2 / Real.pi) := mul_pos hw (by positivity)
      rw [← hs, squeezeLine, squeezeLine, abs_mul, abs_of_pos hk] at hv
      have h1 := abs_lt.1 ((mul_lt_mul_iff_right₀ hk).1 hv)
      rw [← Real.arctan_neg] at h1
      exact abs_lt.2 ⟨Real.arctan_strictMono.lt_iff_lt.1 h1.1,
        Real.arctan_strictMono.lt_iff_lt.1 h1.2⟩
    simpa [f, hodd, hs] using hgε (x, s) hse

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A motion supported in a thin strip about the curve keeps each of the two parts that lie off
the curve and a separating line. -/
lemma mapsTo_part {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) (hcore : ∀ t, b (t, 0) = γ t)
    {η : ℝ} (hη : 0 < η) {g : F → F}
    (hg : IsIsotopicToIdIn (𝓡 2) (b '' (univ ×ˢ Ioo (-η) η)) g) (hgγ : g '' γ.range = γ.range)
    {A B : Set F} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : b '' (univ ×ˢ Ioo (-(2 * η)) (2 * η)) ⊆ A ∪ B ∪ γ.range)
    (hAγ : Disjoint A γ.range) : MapsTo g A A := by
  have hopen : ∀ {J : Set ℝ}, IsOpen J → IsOpen (b '' (univ ×ˢ J)) := fun hJ =>
    hb.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod hJ)
  intro z hz
  by_cases hzV : z ∈ b '' (univ ×ˢ Ioo (-η) η)
  swap
  · rwa [hg.apply_of_notMem hzV]
  obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := hzV
  have hs0 : s ≠ 0 := fun h => disjoint_left.1 hAγ hz (h ▸ ⟨t, (hcore t).symm⟩)
  -- the half strip through the point
  obtain ⟨J, hJo, hJc, hJsub, hsJ, r, hrJ, hr⟩ : ∃ J : Set ℝ, IsOpen J ∧ IsConnected J ∧
      J ⊆ Ioo (-(2 * η)) (2 * η) \ {0} ∧ s ∈ J ∧ ∃ r ∈ J, η ≤ |r| := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact ⟨Ioo (-(2 * η)) 0, isOpen_Ioo, isConnected_Ioo (by linarith),
        fun r hr => ⟨⟨hr.1, hr.2.trans (by linarith)⟩, hr.2.ne⟩, ⟨by linarith [hs.1], h⟩,
        -(3 / 2 * η), ⟨by linarith, by linarith⟩,
        by rw [abs_neg, abs_of_pos] <;> linarith⟩
    · exact ⟨Ioo 0 (2 * η), isOpen_Ioo, isConnected_Ioo (by linarith),
        fun r hr => ⟨⟨lt_trans (by linarith) hr.1, hr.2⟩, hr.1.ne'⟩, ⟨h, by linarith [hs.2]⟩,
        3 / 2 * η, ⟨by linarith, by linarith⟩,
        by rw [abs_of_pos] <;> linarith⟩
  have hoff : Disjoint (b '' (univ ×ˢ J)) γ.range := disjoint_left.2 <| by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨t', ht'⟩
    exact (hJsub hq).2 (hb.injective_mod q (t', 0) ((hcore t').trans ht').symm).1
  set S := b '' (univ ×ˢ J)
  set S' := b '' (univ ×ˢ (Ioo (-(2 * η)) (2 * η) \ {0}))
  have hSA : S ⊆ A := ((hb.isConnected_image_prod hJc).isPreconnected.subset_left_of_subset_union
    hA hB hAB (fun y hy => (hcov (image_mono (prod_mono subset_rfl
      fun r hr => (hJsub hr).1) hy)).resolve_right (disjoint_left.1 hoff hy))
    ⟨_, mem_image_of_mem b ⟨mem_univ t, hsJ⟩, hz⟩)
  have hgS : g '' S ⊆ A := by
    refine ((hb.isConnected_image_prod hJc).image g hg.contMDiff.continuous.continuousOn
      ).isPreconnected.subset_left_of_subset_union hA hB hAB ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      have hyV : y ∈ b '' (univ ×ˢ Ioo (-(2 * η)) (2 * η)) :=
        image_mono (prod_mono subset_rfl fun r hr => (hJsub hr).1) hy
      refine (hcov ((hg.mono (image_mono (prod_mono subset_rfl
        (Ioo_subset_Ioo (by linarith) (by linarith))))).mapsTo hyV)).resolve_right fun h => ?_
      rw [← hgγ, hg.bijective.injective.mem_set_image] at h
      exact disjoint_left.1 hoff hy h
    · have hrS : b (t, r) ∈ S := mem_image_of_mem b ⟨mem_univ t, hrJ⟩
      refine ⟨g (b (t, r)), mem_image_of_mem g hrS, ?_⟩
      rw [hg.apply_of_notMem]
      · exact hSA hrS
      · rintro ⟨q, ⟨-, hq⟩, hqr⟩
        obtain ⟨h2, -⟩ := hb.injective_mod _ _ hqr
        have h2 : q.2 = r := h2
        exact hr.not_gt (abs_lt.2 (by rwa [← h2]))
  exact hgS (mem_image_of_mem g (mem_image_of_mem b ⟨mem_univ t, hsJ⟩))

/-- The annulus off a pants decomposition with one curve has a chart. -/
theorem exists_annulusMap [CompactSpace F] [ConnectedSpace F] {P : SimpleDiagram (𝓡 2) F}
    (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F) (hn : P.numComponents = 1)
    (i : Fin P.numComponents) : Nonempty (AnnulusMap (P.component i)) := by
  have hsub : Subsingleton (Fin P.numComponents) := Fin.subsingleton_iff_le_one.2 hn.le
  have hsupp : P.support = (P.component i).range :=
    (iUnion_subset fun j => by rw [Subsingleton.elim j i]).antisymm
      (subset_iUnion (fun j => (P.component j).range) i)
  obtain ⟨b, hb, -⟩ := P.exists_bands o
  obtain ⟨x, hx⟩ : ∃ x, x ∉ P.support := by
    refine ⟨b i (0, 1), fun h => ?_⟩
    rw [hsupp] at h
    obtain ⟨t, ht⟩ := h
    exact one_ne_zero ((hb i).1.injective_mod (0, 1) (t, 0) (((hb i).2 t).trans ht).symm).1
  obtain ⟨C⟩ := P.nonempty_cappedRegion o (by omega) hx
  have hC := C.numEnds_eq_two hP o hn hx
  obtain ⟨k, others, hoi, hor⟩ := exists_range_eq_compl (m := 1) hC
  obtain ⟨e, he⟩ := C.exists_regionChart hP o k hoi hor (fun _ => 0) one_pos one_lt_two
    (fun _ => ball_subset_ball (by norm_num)) fun i j h => (h (Subsingleton.elim i j)).elim
  set P₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => turnPolar (q.1, 1 + 2 * q.2)
  have hmem : ∀ q : ℝ × ℝ, q.2 ∈ Icc 0 1 → P₀ q ∈ holedDisc (fun _ : Fin 1 => 0) 1 := by
    intro q hq
    simp only [P₀, holedDisc, iUnion_const, Set.mem_sdiff, mem_closedBall_zero_iff,
      mem_ball_zero_iff, norm_turnPolar, abs_of_pos (by linarith [hq.1] : (0 : ℝ) < 1 + 2 * q.2)]
    exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hP₀ : ContDiff ℝ ∞ P₀ :=
    contDiff_turnPolar.comp
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  have hper : ∀ x u, P₀ (x + 1, u) = P₀ (x, u) := fun x u => by
    simp only [P₀, turnPolar]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have hmod : ∀ p q : ℝ × ℝ, p.2 ∈ Icc 0 1 → q.2 ∈ Icc 0 1 → P₀ p = P₀ q →
      p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := fun p q hp hq h => by
    obtain ⟨h2, hm⟩ := turnPolar_eq (p := (p.1, 1 + 2 * p.2)) (q := (q.1, 1 + 2 * q.2))
      (by linarith [hp.1]) (by linarith [hq.1]) h
    exact ⟨by linarith, hm⟩
  have hsphere : ∀ a : ℝ, 0 ≤ a →
      (range fun x => P₀ (x, a)) = sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 + 2 * a) := by
    intro a ha
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      simp [P₀, norm_turnPolar, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * a)]
    · intro hv
      refine ⟨_, (congrArg (fun r => turnPolar (_, r)) ?_).trans (turnPolar_arg v)⟩
      rw [mem_sphere_zero_iff_norm.1 hv]
  refine ⟨⟨e ∘ P₀, fun q hq => ?_, fun q hq => ?_, fun x u => congrArg e (hper x u), ?_, ?_, ?_,
    ?_⟩⟩
  · obtain ⟨Φ, hΦ, hΦe⟩ := he.isLocalDiffeomorphAt _ (hmem q hq)
    filter_upwards [(hP₀.continuous.tendsto q).eventually (Φ.open_source.mem_nhds hΦ)] with p hp
    refine (((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hp)).congr_of_eventuallyEq
      ?_).comp p hP₀.contMDiff.contMDiffAt)
    filter_upwards [Φ.open_source.mem_nhds hp] with w hw using hΦe hw
  · have hd := he.isLocalDiffeomorphAt _ (hmem q hq)
    rw [mfderiv_comp (I' := 𝓡 2) q (hd.contMDiffAt.mdifferentiableAt (by simp))
      (hP₀.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv (f := P₀)]
    refine (hd.mfderivToContinuousLinearEquiv (by simp)).bijective.comp ?_
    have hl : HasFDerivAt (fun q : ℝ × ℝ => (q.1, 1 + 2 * q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 2).const_add 1)
    show Bijective (fderiv ℝ (turnPolar ∘ fun q : ℝ × ℝ => (q.1, 1 + 2 * q.2)) q)
    rw [((contDiff_turnPolar.differentiable (by simp) _).hasFDerivAt.comp q hl).fderiv,
      ContinuousLinearMap.coe_comp]
    refine (bijective_fderiv_turnPolar (by linarith [hq.1])).comp ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (mul_left_cancel₀ (two_ne_zero (α := ℝ)) h2)
    · exact ⟨(b.1, b.2 / 2), Prod.ext rfl (show 2 * (b.2 / 2) = b.2 by ring)⟩
  · intro p q hp hq h
    refine hmod p q (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq) (he.injOn ?_ ?_ h) <;>
    · simp only [P₀, openHoledDisc, iUnion_const, Set.mem_sdiff, mem_ball_zero_iff,
        mem_closedBall_zero_iff, norm_turnPolar]
      rw [abs_of_pos (by linarith [hp.1, hq.1])]
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  · rintro a (rfl | rfl) x y h
    · exact (hmod (x, 0) (y, 0) (by simp) (by simp) (he.injOn_inner 0
        (by simp [P₀, norm_turnPolar]) (by simp [P₀, norm_turnPolar]) h)).2
    · exact (hmod (x, 1) (y, 1) (by simp) (by simp) (he.injOn_outer
        (by norm_num [P₀, norm_turnPolar]) (by norm_num [P₀, norm_turnPolar]) h)).2
  · rw [image_comp, ← hsupp, ← hP.connectedComponentIn_eq_compl o hn hx, ← he.image]
    refine congrArg _ (Subset.antisymm ?_ fun v hv => ?_)
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      simp only [P₀, openHoledDisc, iUnion_const, Set.mem_sdiff, mem_ball_zero_iff,
        mem_closedBall_zero_iff, norm_turnPolar,
        abs_of_pos (by linarith [hq.1] : (0 : ℝ) < 1 + 2 * q.2)]
      constructor <;> linarith [hq.1, hq.2]
    · simp only [openHoledDisc, iUnion_const, Set.mem_sdiff, mem_ball_zero_iff,
        mem_closedBall_zero_iff, not_le] at hv
      obtain ⟨x, hx⟩ := (hsphere ((‖v‖ - 1) / 2) (by linarith)).ge
        (mem_sphere_zero_iff_norm.2 (show ‖v‖ = 1 + 2 * ((‖v‖ - 1) / 2) by ring))
      exact ⟨(x, (‖v‖ - 1) / 2), ⟨trivial, by constructor <;> linarith⟩, hx⟩
  · rintro a (rfl | rfl)
    · rw [show (fun x => (e ∘ P₀) (x, 0)) = e ∘ fun x => P₀ (x, 0) from rfl, range_comp,
        hsphere 0 le_rfl, show (1 : ℝ) + 2 * 0 = 1 by norm_num, he.image_inner 0,
        Subsingleton.elim i (C.curve (others 0))]
    · rw [show (fun x => (e ∘ P₀) (x, 1)) = e ∘ fun x => P₀ (x, 1) from rfl, range_comp,
        hsphere 1 zero_le_one, show (1 : ℝ) + 2 * 1 = 3 by norm_num, he.image_outer,
        Subsingleton.elim i (C.curve k)]

include T in
/-- Motions at the two edges make the chart of the annulus linear in a band at both. -/
theorem AnnulusMap.exists_linear {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    (hcore : ∀ t, b (t, 0) = γ t) :
    ∃ (G : ℝ × ℝ → F) (σ₀ τ₀ σ₁ τ₁ ε : ℝ), (σ₀ = 1 ∨ σ₀ = -1) ∧ (τ₀ = 1 ∨ τ₀ = -1) ∧
      (σ₁ = 1 ∨ σ₁ = -1) ∧ (τ₁ = 1 ∨ τ₁ = -1) ∧ 0 < ε ∧ ε < 1 / 4 ∧
      (∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G q ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G q)) ∧
      (∀ x u, G (x + 1, u) = G (x, u)) ∧
      (∀ p q : ℝ × ℝ, p.2 ∈ Ioo 0 1 → q.2 ∈ Ioo 0 1 → G p = G q →
        p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m) ∧
      G '' (univ ×ˢ Ioo 0 1) = γ.rangeᶜ ∧
      (∀ x v, |v| < ε → G (x, v) = b (σ₀ * x, τ₀ * v)) ∧
      ∀ x v, |v| < ε → G (x, 1 + v) = b (σ₁ * x, τ₁ * v) := by
  classical
  -- the middle line stays clear of a strip about the curve
  set M : Set F := T.toFun '' (Icc 0 1 ×ˢ {1 / 2})
  have hMc : IsCompact M := (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
    fun q hq => (T.contMDiffAt (q := q) (by rw [hq.2]; norm_num)).continuousAt.continuousWithinAt
  have hMline : ∀ x, T.toFun (x, 1 / 2) ∈ M := fun x =>
    ⟨(Int.fract x, 1 / 2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, by
      rw [← apply_add_int_of_periodic T.periodic (Int.fract x) (1 / 2) ⌊x⌋, Int.fract_add_floor]⟩
  have hMγ : ∀ y ∈ M, y ∉ γ.range := by
    rintro _ ⟨q, hq, rfl⟩
    exact T.notMem (by rw [hq.2]; norm_num)
  obtain ⟨r, hr, hrM⟩ := hb.exists_pos_forall_strip_mem hMc.isClosed.isOpen_compl
    fun x => fun h => hMγ _ h ⟨x, (hcore x).symm⟩
  set η := r / 2 with hηdef
  have hη : 0 < η := by positivity
  set V : Set F := b '' (univ ×ˢ Ioo (-η) η)
  have hV : IsOpen V := hb.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hγV : γ.range ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), ⟨trivial, by linarith, hη⟩, hcore t⟩
  obtain ⟨g₀, σ₀, τ₀, hσ₀, hτ₀, hg₀, hgγ₀, ε₀, hε₀, hG₀⟩ :=
    T.exists_straighten hb hcore (.inl rfl) hV hγV
  obtain ⟨g₁, σ₁, τ₁, hσ₁, hτ₁, hg₁, hgγ₁, ε₁, hε₁, hG₁⟩ :=
    T.exists_straighten hb hcore (.inr rfl) hV hγV
  set ε := min (min ε₀ ε₁) (1 / 5 : ℝ)
  -- the two halves of the annulus
  set A : Set F := T.toFun '' (univ ×ˢ Ioo 0 (1 / 2))
  set B : Set F := T.toFun '' (univ ×ˢ Ioo (1 / 2) 1)
  have hopen : ∀ {J : Set ℝ}, IsOpen J → J ⊆ Ioo 0 1 → IsOpen (T.toFun '' (univ ×ˢ J)) := by
    intro J hJ hJsub
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hJsub hq.2)
    obtain ⟨U, hUo, hqU, hinj⟩ : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ q ∈ U ∧ InjOn T.toFun U := by
      refine ⟨Ioo (q.1 - 1 / 4) (q.1 + 1 / 4) ×ˢ Ioo 0 1, isOpen_Ioo.prod isOpen_Ioo,
        ⟨⟨by linarith, by linarith⟩, hJsub hq.2⟩, fun a ha c hc h => ?_⟩
      obtain ⟨h2, m, hm⟩ := T.injective_mod a c ha.2 hc.2 h
      have hm0 : m = 0 := int_eq_zero_of_abs_lt (by
        rw [abs_lt]; constructor <;> linarith [ha.1.1, ha.1.2, hc.1.1, hc.1.2])
      exact Prod.ext (by simpa [hm0] using hm.symm) h2
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T.toFun q :=
      isLocalDiffeomorphAt_of_injOn
        (hUo.inter ((isOpen_univ.prod hJ : IsOpen (univ ×ˢ J))))
        (fun p hp => (T.contMDiffAt (Ioo_subset_Icc_self (hJsub hp.2.2))).contMDiffWithinAt)
        (hinj.mono inter_subset_left)
        (fun p hp => T.bijective_mfderiv p (Ioo_subset_Icc_self (hJsub hp.2.2))) ⟨hqU, hq⟩
    obtain ⟨Φ, hqΦ, hΦ⟩ := hl
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter ((isOpen_univ.prod hJ : IsOpen (univ ×ˢ J)))) inter_subset_left).mem_nhds
      ⟨q, ⟨hqΦ, hq⟩, (hΦ hqΦ).symm⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, hΦ hw.1⟩
  have hA : IsOpen A := hopen isOpen_Ioo (Ioo_subset_Ioo_right (by norm_num))
  have hB : IsOpen B := hopen isOpen_Ioo (Ioo_subset_Ioo_left (by norm_num))
  have hI₀ : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) (1 / 2) → u ∈ Ioo (0 : ℝ) 1 := fun h =>
    ⟨h.1, h.2.trans (by norm_num)⟩
  have hI₁ : ∀ {u : ℝ}, u ∈ Ioo (1 / 2 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 := fun h =>
    ⟨lt_trans (by norm_num) h.1, h.2⟩
  have hAB : Disjoint A B := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have := (T.injective_mod q p (hI₁ hq.2) (hI₀ hp.2) hqp).1
    linarith [hp.2.2, hq.2.1]
  have hAγ : Disjoint A γ.range := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact T.notMem (hI₀ hp.2)
  have hBγ : Disjoint B γ.range := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact T.notMem (hI₁ hp.2)
  have hsplit : ∀ y ∉ γ.range, y ∉ M → y ∈ A ∪ B := by
    intro y hy hyM
    obtain ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ := T.image_Ioo.ge hy
    rcases lt_trichotomy u (1 / 2) with h | rfl | h
    · exact .inl ⟨(x, u), ⟨trivial, hu.1, h⟩, rfl⟩
    · exact absurd (hMline x) hyM
    · exact .inr ⟨(x, u), ⟨trivial, h, hu.2⟩, rfl⟩
  have hcov : b '' (univ ×ˢ Ioo (-(2 * η)) (2 * η)) ⊆ A ∪ B ∪ γ.range := by
    rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    by_cases hγ' : b (t, s) ∈ γ.range
    · exact .inr hγ'
    · exact .inl (hsplit _ hγ' (hrM t s (by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2])))
  have hfix : ∀ {g : F → F}, IsIsotopicToIdIn (𝓡 2) V g → ∀ x, ∀ᶠ y in 𝓝 (T.toFun (x, 1 / 2)),
      g y = y := fun hg x => hg.eventually_eq_self fun h => by
    obtain ⟨⟨t, s⟩, ⟨-, hs⟩, he⟩ := h
    exact hrM t s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) (he.symm ▸ hMline x)
  have hswap : b '' (univ ×ˢ Ioo (-(2 * η)) (2 * η)) ⊆ B ∪ A ∪ γ.range := by
    rwa [union_comm B A]
  have hmapA₀ := mapsTo_part hb hcore hη hg₀ hgγ₀ hA hB hAB hcov hAγ
  have hmapA₁ := mapsTo_part hb hcore hη hg₁ hgγ₁ hA hB hAB hcov hAγ
  have hmapB₀ := mapsTo_part hb hcore hη hg₀ hgγ₀ hB hA hAB.symm hswap hBγ
  have hmapB₁ := mapsTo_part hb hcore hη hg₁ hgγ₁ hB hA hAB.symm hswap hBγ
  have hsurj : ∀ {g : F → F}, IsIsotopicToIdIn (𝓡 2) V g → g '' γ.range = γ.range →
      ∀ (A B : Set F), Disjoint A B → Disjoint A γ.range →
        (∀ y ∉ γ.range, y ∉ M → y ∈ A ∪ B) → Disjoint A M → MapsTo g B B → A ⊆ g '' A := by
    intro g hg hgγ A B hAB hAγ hsplit hAM hB y hy
    obtain ⟨x, rfl⟩ := hg.bijective.surjective y
    refine ⟨x, ?_, rfl⟩
    have hxγ : x ∉ γ.range := fun h =>
      disjoint_left.1 hAγ hy (hgγ.le (mem_image_of_mem g h))
    by_cases hxM : x ∈ M
    · exfalso
      have hxV : x ∉ V := by
        rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
        exact hrM t s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) hxM
      rw [hg.apply_of_notMem hxV] at hy
      exact disjoint_left.1 hAM hy hxM
    · exact (hsplit x hxγ hxM).resolve_right fun h => disjoint_left.1 hAB hy (hB h)
  have hMdisj : ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 1 → q.2 ≠ 1 / 2 → T.toFun q ∉ M := by
    rintro q hq hne ⟨w, hw, hwq⟩
    exact hne ((T.injective_mod w q (by rw [hw.2]; norm_num) hq hwq).1 ▸ hw.2)
  have hAM : Disjoint A M := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact hMdisj p (hI₀ hp.2) hp.2.2.ne
  have hBM : Disjoint B M := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact hMdisj p (hI₁ hp.2) hp.2.1.ne'
  set G : ℝ × ℝ → F := fun q => if q.2 ≤ 1 / 2 then g₀ (T.toFun q) else g₁ (T.toFun q)
  have hGmid : ∀ x, G (x, 1 / 2) = T.toFun (x, 1 / 2) := fun x => by
    simp only [G, le_refl, if_true]
    exact (hfix hg₀ x).self_of_nhds
  refine ⟨G, σ₀, τ₀, σ₁, τ₁, ε, hσ₀, hτ₀, hσ₁, hτ₁, lt_min (lt_min hε₀ hε₁) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun q hq => ?_, fun x u => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hGg⟩ : ∃ g, IsIsotopicToIdIn (𝓡 2) V g ∧ G =ᶠ[𝓝 q] g ∘ T.toFun := by
      rcases lt_trichotomy q.2 (1 / 2) with h | h | h
      · refine ⟨g₀, hg₀, (continuous_snd.tendsto q).eventually (gt_mem_nhds h) |>.mono
          fun p hp => ?_⟩
        simp only [G, if_pos hp.le, comp_apply]
      · refine ⟨g₀, hg₀, ?_⟩
        have hev : ∀ᶠ y in 𝓝 (T.toFun q), g₀ y = y ∧ g₁ y = y := by
          rw [show q = (q.1, 1 / 2) from Prod.ext rfl h]
          exact (hfix hg₀ q.1).and (hfix hg₁ q.1)
        filter_upwards [(T.contMDiffAt (Ioo_subset_Icc_self hq)).continuousAt.eventually hev]
          with p hp
        simp only [G, comp_apply]
        split_ifs
        · rfl
        · rw [hp.1, hp.2]
      · refine ⟨g₁, hg₁, (continuous_snd.tendsto q).eventually (lt_mem_nhds h) |>.mono
          fun p hp => ?_⟩
        simp only [G, if_neg (not_le.2 hp), comp_apply]
    have hd := T.contMDiffAt (Ioo_subset_Icc_self hq)
    obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
    refine ⟨((φ.contMDiff _).comp q hd).congr_of_eventuallyEq hGg, ?_⟩
    rw [hGg.mfderiv_eq, mfderiv_comp q (φ.mdifferentiable (by simp) _)
      (hd.mdifferentiableAt (by simp))]
    exact ((φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (T.bijective_mfderiv q (Ioo_subset_Icc_self hq))
  · simp only [G, T.periodic]
  · intro p q hp hq hpq
    have hside : ∀ w : ℝ × ℝ, w.2 ∈ Ioo 0 1 → (w.2 < 1 / 2 ∧ G w ∈ A) ∨
        (w.2 = 1 / 2 ∧ G w ∈ M) ∨ (1 / 2 < w.2 ∧ G w ∈ B) := by
      intro w hw
      rcases lt_trichotomy w.2 (1 / 2) with h | h | h
      · refine .inl ⟨h, ?_⟩
        simp only [G, h.le, if_true]
        exact hmapA₀ ⟨w, ⟨trivial, hw.1, h⟩, rfl⟩
      · refine .inr (.inl ⟨h, ?_⟩)
        rw [show w = (w.1, 1 / 2) from Prod.ext rfl h, hGmid]
        exact hMline _
      · refine .inr (.inr ⟨h, ?_⟩)
        simp only [G, not_le.2 h, if_false]
        exact hmapB₁ ⟨w, ⟨trivial, h, hw.2⟩, rfl⟩
    have hgg : (q.2 ≤ 1 / 2 ↔ p.2 ≤ 1 / 2) := by
      rcases hside p hp with ⟨h, hp'⟩ | ⟨h, hp'⟩ | ⟨h, hp'⟩ <;>
        rcases hside q hq with ⟨h', hq'⟩ | ⟨h', hq'⟩ | ⟨h', hq'⟩ <;>
        rw [hpq] at hp'
      all_goals first
        | exact ⟨fun _ => by linarith, fun _ => by linarith⟩
        | exact ⟨fun _ => by linarith, fun _ => absurd (le_refl (p.2)) (by linarith)⟩
        | exact absurd hq' (disjoint_left.1 hAB hp')
        | exact absurd hp' (disjoint_left.1 hAB hq')
        | exact absurd hq' (disjoint_left.1 hBM hp')
        | exact absurd hp' (disjoint_left.1 hBM hq')
    refine T.injective_mod p q hp hq ?_
    simp only [G, hgg] at hpq
    split_ifs at hpq
    exacts [hg₀.bijective.injective hpq, hg₁.bijective.injective hpq]
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ h
      simp only [G] at h
      split_ifs at h
      · rw [← hgγ₀, hg₀.bijective.injective.mem_set_image] at h
        exact T.notMem hq h
      · rw [← hgγ₁, hg₁.bijective.injective.mem_set_image] at h
        exact T.notMem hq h
    · by_cases hyM : y ∈ M
      · obtain ⟨w, hw, rfl⟩ := hyM
        refine ⟨(w.1, 1 / 2), ⟨trivial, by norm_num⟩, ?_⟩
        rw [hGmid, ← show w.2 = 1 / 2 from hw.2]
      rcases hsplit y hy hyM with h | h
      · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hsurj hg₀ hgγ₀ A B hAB hAγ hsplit hAM hmapB₀ h
        exact ⟨q, ⟨trivial, hI₀ hq.2⟩, by simp only [G, if_pos hq.2.2.le]⟩
      · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hsurj hg₁ hgγ₁ B A hAB.symm hBγ
          (fun z hz hzM => (hsplit z hz hzM).symm) hBM hmapA₁ h
        exact ⟨q, ⟨trivial, hI₁ hq.2⟩, by simp only [G, if_neg (not_le.2 hq.2.1)]⟩
  · intro x v hv
    have h5 : |v| < 1 / 5 := hv.trans_le (min_le_right _ _)
    simp only [G, if_pos (show v ≤ 1 / 2 by linarith [le_abs_self v])]
    simpa using hG₀ x v (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · intro x v hv
    have h5 : |v| < 1 / 5 := hv.trans_le (min_le_right _ _)
    simp only [G, if_neg (show ¬(1 + v ≤ 1 / 2) by linarith [neg_abs_le v])]
    exact hG₁ x v (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))

/-- The reflection of one sign against another is detected by the orientation: the two signs of
the first variable agree. -/
lemma eq_of_preservesOrientation {σ₀ σ₁ τ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hτ : τ = 1 ∨ τ = -1) {p p' : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))}
    (h₀ : PreservesOrientation ((σ₀ • LinearMap.fst ℝ ℝ ℝ).prod (τ • LinearMap.snd ℝ ℝ ℝ)) p p')
    (h₁ : PreservesOrientation ((σ₁ • LinearMap.fst ℝ ℝ ℝ).prod (τ • LinearMap.snd ℝ ℝ ℝ)) p p') :
    σ₁ = σ₀ := by
  set L₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (σ₀ • LinearMap.fst ℝ ℝ ℝ).prod (τ • LinearMap.snd ℝ ℝ ℝ)
  set L₁ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (σ₁ • LinearMap.fst ℝ ℝ ℝ).prod (τ • LinearMap.snd ℝ ℝ ℝ)
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  have hσσ : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> simp
  have hinv : L₀ ∘ₗ L₀ = LinearMap.id := by
    ext <;> simp [L₀, hττ, hσσ]
  have h₀' : PreservesOrientation L₀ p' p :=
    PreservesOrientation.of_comp_left h₀ (hinv.symm ▸ preservesOrientation_id p')
  have hR := (preservesOrientation_self_iff_det_pos _ p').1 (h₀'.comp h₁)
  by_contra hne
  have hσ : σ₁ * σ₀ = -1 := by
    rcases hσ₀ with rfl | rfl <;> rcases hσ₁ with rfl | rfl <;> simp at hne ⊢
  have hprod : L₁ ∘ₗ L₀ = ((-1 : ℝ) • LinearMap.id).prodMap (LinearMap.id) := by
    ext <;> simp [L₀, L₁, hττ, hσ]
  rw [hprod, LinearMap.det_prodMap] at hR
  simp at hR
  linarith

end TorusChart

open TorusChart in
/-- **Periodic coordinates.** On a connected closed oriented surface with a pants decomposition of
one curve a band about the curve extends to coordinates of period one in both variables. -/
theorem SimpleDiagram.IsPantsDecomposition.exists_torusChart [CompactSpace F] [ConnectedSpace F]
    {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (hn : P.numComponents = 1) {i : Fin P.numComponents} {b : ℝ × ℝ → F}
    (hb : IsAnnularBand (𝓡 2) b) (hcore : ∀ t, b (t, 0) = P.component i t) :
    ∃ K : ℝ × ℝ → F, IsTorusChart K ∧
      ∃ ε > 0, ∀ x u, |u| < ε → K (x, u) = b (x, u) := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨T⟩ := exists_annulusMap hP o hn i
  obtain ⟨G, σ₀, τ₀, σ₁, τ₁, ε, hσ₀, hτ₀, hσ₁, hτ₁, hε, hε4, hGd, hGp, hGi, hGr, hG₀, hG₁⟩ :=
    T.exists_linear hb hcore
  -- the ends of the strip lie on the two sides of the curve
  obtain rfl : τ₁ = τ₀ := by
    by_contra hne
    have hτ : τ₁ = -τ₀ := by
      rcases hτ₀ with rfl | rfl <;> rcases hτ₁ with rfl | rfl <;> simp at hne ⊢
    have hv : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have he : G (0, ε / 2) = G (0, 1 + -(ε / 2)) := by
      rw [hG₀ 0 _ hv, hG₁ 0 _ (by rwa [abs_neg]), hτ, neg_mul_neg, mul_zero, mul_zero]
    have := (hGi _ _ (by constructor <;> dsimp only <;> linarith)
      (by constructor <;> dsimp only <;> linarith) he).1
    simp only at this
    linarith
  -- the orientation makes the two signs along the curve agree
  obtain rfl : σ₁ = σ₀ := by
    let q := ManifoldOrientation.ofVectorSpace (finBasis ℝ (ℝ × ℝ)).orientation
    have hconn : IsPreconnected ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      isPreconnected_univ.prod isPreconnected_Ioo
    obtain ⟨o', ho'⟩ : ∃ o' : ManifoldOrientation (𝓡 2) F,
        ∀ z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1, PreservesOrientationAt q o' G z := by
      have hm : ((0 : ℝ), (1 / 2 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := ⟨trivial, by norm_num⟩
      have key : ∀ o' : ManifoldOrientation (𝓡 2) F, PreservesOrientationAt q o' G (0, 1 / 2) →
          ∀ z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1, PreservesOrientationAt q o' G z :=
        fun o' h z hz => h.of_isPreconnected hconn (fun y hy => (hGd y hy.2).1.of_le (by simp))
          (fun y hy => (hGd y hy.2).2) hm hz
      rcases preservesOrientationAt_or_neg (o := q) (o' := o) (hGd _ hm.2).2 with h | h
      exacts [⟨o, key o h⟩, ⟨-o, key _ h⟩]
    obtain ⟨p', hp'⟩ : ∃ p' : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))),
        ∀ z, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p') o' b z := by
      let p := (finBasis ℝ (ℝ × ℝ)).orientation
      have key : ∀ p', PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p') o' b (0, 0) →
          ∀ z, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p') o' b z :=
        fun p' h z => h.of_isPreconnected isPreconnected_univ
          (fun y _ => hb.contMDiff.contMDiffAt.of_le (by simp))
          (fun y _ => hb.bijective_mfderiv y) (mem_univ _) (mem_univ z)
      rcases preservesOrientationAt_or_neg (o := q) (o' := o') (hb.bijective_mfderiv (0, 0))
        with h | h
      · exact ⟨p, key p h⟩
      · refine ⟨-p, key _ ?_⟩
        rw [show ManifoldOrientation.ofVectorSpace (-p) = -q from by ext x; rfl]
        exact preservesOrientationAt_neg_left_iff.2 h
    have hlin : ∀ (σ a : ℝ), (∀ x v, |v| < ε → G (x, a + v) = b (σ * x, τ₁ * v)) →
        ∀ z : ℝ × ℝ, |z.2 - a| < ε → z.2 ∈ Ioo 0 1 → PreservesOrientation
          ((σ • LinearMap.fst ℝ ℝ ℝ).prod (τ₁ • LinearMap.snd ℝ ℝ ℝ))
          (finBasis ℝ (ℝ × ℝ)).orientation p' := by
      intro σ a h z hz hzI
      set A : ℝ × ℝ → ℝ × ℝ := fun w => (σ * w.1, τ₁ * (w.2 - a))
      have hA : HasFDerivAt A ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (τ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
        (hasFDerivAt_fst.const_mul σ).prodMk ((hasFDerivAt_snd.sub_const a).const_mul τ₁)
      have hev : b ∘ A =ᶠ[𝓝 z] G := by
        filter_upwards [(((continuous_snd.sub continuous_const).abs).tendsto z).eventually
          (gt_mem_nhds hz)] with w hw
        simpa [A] using (h w.1 (w.2 - a) hw).symm
      have hpA : PreservesOrientationAt q (ManifoldOrientation.ofVectorSpace p') A z :=
        (hp' (A z)).of_comp_left ((ho' z ⟨trivial, hzI⟩).congr hev)
          (hb.contMDiff.mdifferentiableAt (by simp)) hA.differentiableAt.mdifferentiableAt
      unfold PreservesOrientationAt differential at hpA
      rw [mfderiv_eq_fderiv, hA.fderiv] at hpA
      exact hpA
    exact eq_of_preservesOrientation hσ₀ hσ₁ hτ₁
      (hlin σ₀ 0 (fun x v hv => by rw [zero_add]; exact hG₀ x v hv) (0, ε / 2)
        (by rw [sub_zero]; exact (abs_of_pos (half_pos hε)).trans_lt (by linarith))
        (by constructor <;> dsimp only <;> linarith))
      (hlin σ₁ 1 hG₁ (0, 1 - ε / 2) (by rw [abs_lt]; constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith))
  -- extend periodically
  have hsurjσ : ∀ x : ℝ, σ₁ * (σ₁ * x) = x := fun x => by rcases hσ₁ with rfl | rfl <;> simp
  set K₀ : ℝ × ℝ → F := fun q => G (σ₁ * q.1, if τ₁ = 1 then q.2 else 1 - q.2)
  have hper : ∀ x u, G (x + 1, u) = G (x, u) := hGp
  have hσper : ∀ x u, G (σ₁ * (x + 1), u) = G (σ₁ * x, u) := fun x u => by
    rcases hσ₁ with rfl | rfl
    · simp only [one_mul, hper]
    · rw [← hper (-1 * (x + 1)) u]; ring_nf
  have hK₀ : ∀ x v, |v| < ε → K₀ (x, v) = b (x, v) ∧ K₀ (x, 1 + v) = b (x, v) := by
    intro x v hv
    rcases hτ₁ with rfl | rfl
    · simp only [K₀, if_true, hG₀ _ v hv, hG₁ _ v hv, hsurjσ, one_mul, and_self]
    · simp only [K₀, if_neg (by norm_num : ¬((-1 : ℝ) = 1))]
      rw [show 1 - v = 1 + -v by ring, show 1 - (1 + v) = -v by ring, hG₁ _ _ (by rwa [abs_neg]),
        hG₀ _ _ (by rwa [abs_neg]), hsurjσ]
      simp
  have hflip : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → (if τ₁ = 1 then u else 1 - u) ∈ Ioo (0 : ℝ) 1 :=
    fun u hu => by split_ifs <;> [exact hu; constructor <;> linarith [hu.1, hu.2]]
  set K : ℝ × ℝ → F := fun q =>
    if Int.fract q.2 = 0 then b (q.1, 0) else K₀ (q.1, Int.fract q.2)
  have hnear : ∀ (m : ℤ) (x v : ℝ), |v| < ε → K (x, m + v) = b (x, v) := by
    intro m x v hv
    obtain ⟨h1, h2⟩ := abs_lt.1 hv
    simp only [K, Int.fract_intCast_add]
    rcases lt_trichotomy v 0 with h | rfl | h
    · have hf : Int.fract v = 1 + v := Int.fract_eq_iff.2
        ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      rw [hf, if_neg (by linarith)]
      exact (hK₀ x v hv).2
    · simp
    · rw [Int.fract_eq_self.2 ⟨h.le, by linarith⟩, if_neg h.ne']
      exact (hK₀ x v hv).1
  have hsmooth : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ K q ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K q) := by
    intro q
    set n : ℤ := ⌊q.2⌋
    by_cases hq : Int.fract q.2 = 0
    · have hqn : q.2 = n := by rw [Int.fract] at hq; linarith
      have hev : K =ᶠ[𝓝 q] b ∘ fun w : ℝ × ℝ => (w.1, w.2 - n) := by
        filter_upwards [(((continuous_snd.sub continuous_const).abs).tendsto q).eventually
          (gt_mem_nhds (show |q.2 - n| < ε by rwa [hqn, sub_self, abs_zero]))] with w hw
        simpa using hnear n w.1 (w.2 - n) hw
      have hA : HasFDerivAt (fun w : ℝ × ℝ => (w.1, w.2 - n))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
        (hasFDerivAt_id q).sub_const ((0 : ℝ), (n : ℝ)) |>.congr_of_eventuallyEq
          (.of_forall fun w => by simp [Prod.ext_iff])
      refine ⟨((hb.contMDiff _).comp q
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffAt
          ).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp q (hb.contMDiff.mdifferentiableAt (by simp))
        hA.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv (f := fun w : ℝ × ℝ => (w.1, w.2 - (n : ℝ))),
        hA.fderiv]
      exact (hb.bijective_mfderiv _).comp bijective_id
    · have hlo : (n : ℝ) < q.2 := (Int.floor_le _).lt_of_ne fun h => hq (by
        rw [Int.fract, h, sub_self])
      set A : ℝ × ℝ → ℝ × ℝ := fun w => (σ₁ * w.1, if τ₁ = 1 then w.2 - n else 1 - (w.2 - n))
      have hev : K =ᶠ[𝓝 q] G ∘ A := by
        filter_upwards [(continuous_snd.tendsto q).eventually
          (isOpen_Ioo.mem_nhds ⟨hlo, Int.lt_floor_add_one q.2⟩)] with w hw
        have hf : Int.fract w.2 = w.2 - n := Int.fract_eq_iff.2
          ⟨by linarith [hw.1], by linarith [hw.2], n, by ring⟩
        simp only [K, hf, if_neg (sub_ne_zero.2 hw.1.ne'), K₀, comp_apply, A]
      have hAc : ContDiff ℝ ∞ A := by
        refine (contDiff_const.mul contDiff_fst).prodMk ?_
        split_ifs
        · exact contDiff_snd.sub contDiff_const
        · exact contDiff_const.sub (contDiff_snd.sub contDiff_const)
      have hAI : (A q).2 ∈ Ioo (0 : ℝ) 1 :=
        hflip (q.2 - n) ⟨by linarith, by linarith [Int.lt_floor_add_one q.2]⟩
      refine ⟨((hGd _ hAI).1.comp q hAc.contMDiff.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp q ((hGd _ hAI).1.mdifferentiableAt (by simp))
        (hAc.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv (f := A)]
      refine (hGd _ hAI).2.comp ?_
      have hA : HasFDerivAt A ((σ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (τ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        rcases hτ₁ with rfl | rfl
        · simp only [A, if_true, one_smul]
          exact (hasFDerivAt_fst.const_mul σ₁).prodMk (hasFDerivAt_snd.sub_const _)
        · simp only [A, if_neg (by norm_num : ¬((-1 : ℝ) = 1))]
          rw [show (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ = -ContinuousLinearMap.snd ℝ ℝ ℝ from by
              ext <;> simp]
          exact (hasFDerivAt_fst.const_mul σ₁).prodMk
            ((hasFDerivAt_snd.sub_const (n : ℝ)).const_sub (1 : ℝ))
      rw [hA.fderiv]
      have hττ : τ₁ * τ₁ = 1 := by rcases hτ₁ with rfl | rfl <;> simp
      have hinv : Involutive fun w : ℝ × ℝ => (σ₁ * w.1, τ₁ * w.2) := fun w =>
        Prod.ext (hsurjσ _) (show τ₁ * (τ₁ * w.2) = w.2 by rw [← mul_assoc, hττ, one_mul])
      exact hinv.bijective
  refine ⟨K, ⟨fun q => (hsmooth q).1, fun q => (hsmooth q).2, fun x u => ?_, fun x u => ?_, ?_,
    ?_⟩, ε, hε, fun x u hu => by simpa using hnear 0 x u hu⟩
  · simp only [K, K₀, hb.periodic, hσper]
  · simp only [K, Int.fract_add_one]
  · intro p q hpq
    have hoff : ∀ w : ℝ × ℝ, Int.fract w.2 ≠ 0 → K w ∉ (P.component i).range := fun w hw h => by
      simp only [K, if_neg hw, K₀] at h
      exact hGr.le ⟨_, ⟨trivial, hflip _ ⟨(Int.fract_nonneg _).lt_of_ne' hw,
        Int.fract_lt_one _⟩⟩, rfl⟩ h
    have hon : ∀ w : ℝ × ℝ, Int.fract w.2 = 0 → K w ∈ (P.component i).range := fun w hw => by
      simp only [K, if_pos hw]
      exact ⟨w.1, (hcore _).symm⟩
    suffices h : Int.fract p.2 = Int.fract q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m by
      obtain ⟨h2, m, hm⟩ := h
      obtain ⟨n, hn'⟩ := Int.fract_eq_fract.1 h2.symm
      exact ⟨m, n, Prod.ext hm (by linarith)⟩
    by_cases hp : Int.fract p.2 = 0 <;> by_cases hq : Int.fract q.2 = 0
    · simp only [K, if_pos hp, if_pos hq] at hpq
      exact ⟨hp.trans hq.symm, (hb.injective_mod _ _ hpq).2⟩
    · exact absurd (hpq ▸ hon p hp) (hoff q hq)
    · exact absurd (hpq ▸ hon q hq) (hoff p hp)
    · simp only [K, if_neg hp, if_neg hq, K₀] at hpq
      obtain ⟨h2, m, hm⟩ := hGi _ _ (hflip _ ⟨(Int.fract_nonneg _).lt_of_ne' hp,
        Int.fract_lt_one _⟩) (hflip _ ⟨(Int.fract_nonneg _).lt_of_ne' hq, Int.fract_lt_one _⟩) hpq
      refine ⟨by split_ifs at h2 <;> linarith, ?_⟩
      rcases hσ₁ with rfl | rfl
      · exact ⟨m, by simpa using hm⟩
      · exact ⟨-m, by push_cast; linarith⟩
  · intro y
    by_cases hy : y ∈ (P.component i).range
    · obtain ⟨t, rfl⟩ := hy
      exact ⟨(t, 0), by simp [K, hcore]⟩
    · obtain ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ := hGr.ge hy
      have hflip2 : (if τ₁ = 1 then (if τ₁ = 1 then u else 1 - u)
          else 1 - if τ₁ = 1 then u else 1 - u) = u := by split_ifs <;> ring
      have hw := hflip u hu
      refine ⟨(σ₁ * x, if τ₁ = 1 then u else 1 - u), ?_⟩
      simp only [K, Int.fract_eq_self.2 ⟨hw.1.le, hw.2⟩, if_neg hw.1.ne', K₀, hsurjσ, hflip2]

end Canon

end
