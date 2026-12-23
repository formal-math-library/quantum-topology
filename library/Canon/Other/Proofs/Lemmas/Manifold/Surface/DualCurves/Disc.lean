import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Delete
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel

/-!
# Deleting a null-homotopic dual circle

A null-homotopic circle bounds a disc, and the labels outside continue over the disc, so such a
circle is deleted with all circles inside it.

## Main definitions

* `Canon.DualCurves.coreLoop`: once round a circle.

## Main results

* `Canon.DualCurves.exists_card_lt_of_nullhomotopic`
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff Real unitInterval
open Path.Homotopic (Quotient)

namespace Canon

/-- In the image of an embedded disc paths with common ends are homotopic. -/
theorem IsDiscMap.homotopic {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}
    (hg : IsDiscMap g) {a b : X} (η η' : Path a b) (hη : ∀ t, η t ∈ g '' closedBall 0 1)
    (hη' : ∀ t, η' t ∈ g '' closedBall 0 1) : η.Homotopic η' := by
  have hinv := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hg.continuousOn hg.injOn
  set v : X → ℂ := invFunOn g (closedBall 0 1)
  have hball : ∀ {y}, y ∈ g '' closedBall 0 1 → v y ∈ closedBall (0 : ℂ) 1 ∧ g (v y) = y :=
    fun hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  let w : I × I → ℂ := fun q =>
    (1 - ((q.1 : I) : ℝ)) • v (η q.2) + ((q.1 : I) : ℝ) • v (η' q.2)
  have hw : ∀ q, w q ∈ closedBall (0 : ℂ) 1 := fun q =>
    convex_closedBall (0 : ℂ) 1 (hball (hη q.2)).1 (hball (hη' q.2)).1 (sub_nonneg.2 q.1.2.2)
      q.1.2.1 (sub_add_cancel 1 _)
  have hwc : Continuous w := by
    have h1 : Continuous fun q : I × I => v (η q.2) :=
      hinv.comp_continuous (η.continuous.comp continuous_snd) fun q => hη q.2
    have h2 : Continuous fun q : I × I => v (η' q.2) :=
      hinv.comp_continuous (η'.continuous.comp continuous_snd) fun q => hη' q.2
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h1).add
      ((continuous_subtype_val.comp continuous_fst).smul h2)
  refine ⟨{
    toFun := fun q => g (w q)
    continuous_toFun := hg.continuousOn.comp_continuous hwc hw
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun u i hi => ?_ }⟩
  · show g (w (0, t)) = η t
    simp only [w, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact (hball (hη t)).2
  · show g (w (1, t)) = η' t
    simp only [w, Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    exact (hball (hη' t)).2
  · show g (w (u, i)) = η i
    have he : η' i = η i := by
      rcases hi with rfl | rfl
      exacts [η'.source.trans η.source.symm, η'.target.trans η.target.symm]
    simp only [w, he, ← add_smul, sub_add_cancel, one_smul]
    exact (hball (hη i)).2

/-- A null-homotopic core spans a singular disc that is injective on its rim. -/
theorem IsAnnularBand.exists_singularDisc {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    (h : he.coreLoop.Homotopic (Path.refl (e (0, 0)))) :
    ∃ F : ℂ → M, ContinuousOn F (closedBall 0 1) ∧ InjOn F (sphere 0 1) ∧
      F '' sphere 0 1 = range he.coreLoop := by
  classical
  obtain ⟨D, hD⟩ := exists_disc_of_homotopic_refl h
  let r := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, r z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by simpa using hz
  let F : ℂ → M := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then D ⟨r z, hmem z hz⟩ else e (0, 0)
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, ∃ θ : I, r z = rimLoop θ ∧ F z = he.coreLoop θ := by
    intro z hz
    obtain ⟨θ, hθ⟩ := exists_rimLoop_eq ⟨r z, by simpa using hz⟩
    refine ⟨θ, (congrArg Subtype.val hθ).symm, ?_⟩
    rw [← hD θ]
    simp only [F, dif_pos (sphere_subset_closedBall hz)]
    refine congrArg D (Subtype.ext ?_)
    exact (congrArg Subtype.val hθ).symm
  refine ⟨F, continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz w hw hzw => ?_,
    Subset.antisymm ?_ fun y hy => ?_⟩
  · exact (D.continuous.comp ((r.continuous.comp continuous_subtype_val).subtype_mk
      fun z => hmem z.1 z.2)).congr fun z => by simp only [domRestrict_apply, F, dif_pos z.2]; rfl
  · obtain ⟨θ, hθ, hθz⟩ := hrim z hz
    obtain ⟨θ', hθ', hθw⟩ := hrim w hw
    replace hzw : e ((θ : ℝ), 0) = e ((θ' : ℝ), 0) := hθz.symm.trans (hzw.trans hθw)
    obtain ⟨-, m, hm : (θ' : ℝ) = θ + m⟩ := he.injective_mod _ _ hzw
    refine r.injective (hθ.trans (Eq.trans ?_ hθ'.symm))
    show turnPolar ((θ : ℝ), 1) = turnPolar ((θ' : ℝ), 1)
    rw [hm]
    simp only [turnPolar]
    congr 2
    push_cast
    rw [mul_add, add_mul, Complex.exp_add,
      show 2 * (π : ℂ) * (m : ℂ) * Complex.I = m * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, -, hθ⟩ := hrim z hz
    exact ⟨θ, hθ.symm⟩
  · obtain ⟨t, rfl⟩ := hy
    refine ⟨r.symm (rimLoop t), by simp, ?_⟩
    rw [← hD t]
    simp only [F, dif_pos (by simp : r.symm (rimLoop t) ∈ closedBall (0 : ℂ) 1)]
    refine congrArg D (Subtype.ext ?_)
    exact r.apply_symm_apply _

namespace DualCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

/-- Once round a circle from its base point. -/
abbrev coreLoop (c : Fin C.card) : Path (C.band c (0, 0)) (C.band c (0, 0)) :=
  (C.isAnnularBand c).coreLoop

theorem exists_coreLoop_eq (c : Fin C.card) {y : M} (hy : y ∈ C.core c) :
    ∃ t : I, C.coreLoop c t = y := by
  obtain ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩ := hy
  refine ⟨⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
  show C.band c (Int.fract x, 0) = C.band c (x, 0)
  conv_rhs => rw [← Int.fract_add_floor x]
  exact ((C.isAnnularBand c).apply_add_int _ _ _).symm

theorem coreLoop_mem_core (c : Fin C.card) (t : I) : C.coreLoop c t ∈ C.core c :=
  C.apply_zero_mem_core c t

theorem joinedIn_core (c : Fin C.card) {a b : M} (ha : a ∈ C.core c) (hb : b ∈ C.core c) :
    JoinedIn (C.core c) a b := by
  have hr : range (C.coreLoop c) = C.core c := Subset.antisymm
    (range_subset_iff.2 (C.coreLoop_mem_core c)) fun y hy => C.exists_coreLoop_eq c hy
  rw [← hr] at ha hb ⊢
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
  exact (isPathConnected_range (C.coreLoop c).continuous).joinedIn _ ha _ hb

/-- A band that meets the frontier of a region at most in its circle has each open side inside
the region or off it. -/
theorem side_subset_or_disjoint {K : Set M} (hK : IsClosed K) (d : Fin C.card) {J : Set ℝ}
    (hJ : Convex ℝ J) (hfr : ∀ x s, s ∈ J → C.band d (x, s) ∉ frontier K) :
    C.band d '' (univ ×ˢ J) ⊆ interior K ∨ Disjoint (C.band d '' (univ ×ˢ J)) K := by
  have hpc : IsPreconnected (C.band d '' (univ ×ˢ J)) :=
    (convex_univ.prod hJ).isPreconnected.image _
      (C.isAnnularBand d).contMDiff.continuous.continuousOn
  have hsub : C.band d '' (univ ×ˢ J) ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    refine or_iff_not_imp_left.2 fun h1 h2 => hfr x s hs ?_
    exact ⟨subset_closure h2, h1⟩
  rcases hpc.subset_or_subset isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub with h | h
  exacts [.inl h, .inr (disjoint_compl_left.mono_left h)]

/-- A closed disc bounded by a circle is on one side of it in its band. -/
theorem exists_side [T2Space M] [IsManifold (𝓡 2) ∞ M] (c : Fin C.card) {G : ℂ → M}
    (hG : IsDiscMap G) (hX : HasPlaneCharts M) (hGc : G '' sphere 0 1 = C.core c)
    (hfr : frontier (G '' closedBall 0 1) ⊆ C.core c) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ x s, C.band c (x, s) ∈ G '' closedBall 0 1 ↔ 0 ≤ ε * s := by
  set K := G '' closedBall 0 1
  have hK : IsClosed K := hG.isCompact_image.isClosed
  have hzero : ∀ x, C.band c (x, 0) ∈ K := fun x =>
    image_mono sphere_subset_closedBall (hGc.ge (C.apply_zero_mem_core c x))
  have hside : ∀ {J : Set ℝ}, Convex ℝ J → (0 : ℝ) ∉ J →
      C.band c '' (univ ×ˢ J) ⊆ interior K ∨ Disjoint (C.band c '' (univ ×ˢ J)) K :=
    fun {J} hJ hJ0 => C.side_subset_or_disjoint hK c hJ fun x s hs h =>
      hJ0 ((C.band_mem_iff c x s).1
      (C.core_subset_bandCores c (hfr h)) ▸ hs)
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, G z₁ = C.band c (0, 0) ∧ ‖z₁‖ = 1 := by
    obtain ⟨z, hz, h⟩ := hGc.ge (C.apply_zero_mem_core c 0)
    exact ⟨z, h, mem_sphere_zero_iff_norm.1 hz⟩
  have hcase : ∀ {ε : ℝ}, ε ≠ 0 →
      (∀ x s, 0 < ε * s → C.band c (x, s) ∈ K) →
      (∀ x s, ε * s < 0 → C.band c (x, s) ∉ K) →
        ∀ x s, C.band c (x, s) ∈ K ↔ 0 ≤ ε * s := fun {ε} hε h1 h2 x s => by
    rcases lt_trichotomy (ε * s) 0 with h | h | h
    · exact iff_of_false (h2 x s h) (not_le.2 h)
    · refine iff_of_true ?_ h.ge
      rw [(mul_eq_zero.1 h).resolve_left hε]
      exact hzero x
    · exact iff_of_true (h1 x s h) h.le
  rcases hside (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with hp | hp <;>
    rcases hside (convex_Iio 0) (lt_irrefl (0 : ℝ)) with hn | hn
  · -- both sides inside: the circle would be interior
    exfalso
    refine hG.notMem_interior hX hz₁.2 ?_
    rw [hz₁.1]
    refine interior_maximal ?_ (C.isAnnularBand c).isLocalDiffeomorph.isOpenMap.isOpen_range
      (mem_range_self _)
    rintro _ ⟨⟨x, s⟩, rfl⟩
    rcases lt_trichotomy s 0 with h | rfl | h
    exacts [interior_subset (hn ⟨(x, s), ⟨mem_univ _, h⟩, rfl⟩), hzero x,
      interior_subset (hp ⟨(x, s), ⟨mem_univ _, h⟩, rfl⟩)]
  · refine ⟨1, one_ne_zero, hcase one_ne_zero (fun x s h => ?_) fun x s h => ?_⟩
    · exact interior_subset (hp ⟨(x, s), ⟨mem_univ _, show 0 < s by linarith⟩, rfl⟩)
    · exact disjoint_left.1 hn ⟨(x, s), ⟨mem_univ _, show s < 0 by linarith⟩, rfl⟩
  · refine ⟨-1, by norm_num, hcase (by norm_num) (fun x s h => ?_) fun x s h => ?_⟩
    · exact interior_subset (hn ⟨(x, s), ⟨mem_univ _, show s < 0 by linarith⟩, rfl⟩)
    · exact disjoint_left.1 hp ⟨(x, s), ⟨mem_univ _, show 0 < s by linarith⟩, rfl⟩
  · -- the open disc would miss the band
    exfalso
    obtain ⟨_, ⟨⟨x, s⟩, rfl⟩, z, hz, hzq⟩ := mem_closure_iff.1
      (hG.mem_closure_image_ball hz₁.2.le) _
      (C.isAnnularBand c).isLocalDiffeomorph.isOpenMap.isOpen_range
      (by rw [hz₁.1]; exact mem_range_self _)
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact disjoint_left.1 hn ⟨(x, s), ⟨mem_univ _, h⟩, rfl⟩ ⟨z, ball_subset_closedBall hz, hzq⟩
    · obtain ⟨w, hw, hwq⟩ := hGc.ge (C.apply_zero_mem_core c x)
      obtain rfl := hG.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz)
        (hwq.trans hzq.symm)
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · exact disjoint_left.1 hp ⟨(x, s), ⟨mem_univ _, h⟩, rfl⟩ ⟨z, ball_subset_closedBall hz, hzq⟩

/-- A null-homotopic circle may be deleted, with the circles in the disc that it bounds. -/
theorem exists_card_lt_of_nullhomotopic [T2Space M] [IsManifold (𝓡 2) ∞ M] (c : Fin C.card)
    (h : (C.coreLoop c).Homotopic (Path.refl (C.band c (0, 0)))) :
    ∃ C' : DualCurves T x₀, C'.card < C.card := by
  have hX : HasPlaneCharts M := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, by simp⟩
  obtain ⟨F, hF, hFi, hFc⟩ := (C.isAnnularBand c).exists_singularDisc h
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX hF hFi
  have hGc : G '' sphere 0 1 = C.core c := hGs.trans (hFc.trans (Subset.antisymm
    (range_subset_iff.2 (C.coreLoop_mem_core c)) fun _ hy => C.exists_coreLoop_eq c hy))
  set K := G '' closedBall 0 1
  have hK : IsClosed K := hG.isCompact_image.isClosed
  have hfr : frontier K ⊆ C.core c := fun x hx => by
    rw [← hGc]
    obtain ⟨z, hz, rfl⟩ := hK.frontier_subset hx
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
    · exact absurd (interior_maximal (image_mono ball_subset_closedBall)
        (hG.isOpen_image_ball hX) ⟨z, mem_ball_zero_iff.2 h', rfl⟩) hx.2
    · exact ⟨z, mem_sphere_zero_iff_norm.2 h', rfl⟩
  obtain ⟨ε, hε, hside⟩ := C.exists_side c hG hX hGc hfr
  have hcK : C.core c ⊆ K := hGc ▸ image_mono sphere_subset_closedBall
  -- the label outside, continued over the disc
  obtain ⟨f, hf, hfε⟩ : ∃ (f : V × V → V) (_ : ∀ (g : FundamentalGroup M x₀) e,
    f (g • e) = g • f e),
      ∀ e, (0 < ε → f e = e.1) ∧ (ε < 0 → f e = e.2) := by
    rcases hε.lt_or_gt with hε' | hε'
    · exact ⟨Prod.snd, fun _ _ => rfl, fun e => ⟨fun h' => absurd h' hε'.not_gt, fun _ => rfl⟩⟩
    · exact ⟨Prod.fst, fun _ _ => rfl, fun e => ⟨fun _ => rfl, fun h' => absurd h' hε'.not_gt⟩⟩
  have h₁ : ∀ y ∈ K, ∃ z ∈ C.core c, ∃ η : Path y z, ∀ t, η t ∈ K := fun y hy => by
    obtain ⟨η, hη⟩ := (((convex_closedBall (0 : ℂ) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩).image' hG.continuousOn).joinedIn y hy _
        (hcK (C.apply_zero_mem_core c 0))
    exact ⟨_, C.apply_zero_mem_core c 0, η, hη⟩
  let Lf : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) K :=
    ((C.edge.restrict (C.core_subset_bandCores c)).mapLabel f hf).extend h₁ fun a b ha hb ζ hζ =>
      let ⟨ζ', hζ'⟩ := C.joinedIn_core c ha hb
      ⟨ζ', hζ', hG.homotopic ζ ζ' hζ fun t => hcK (hζ' t)⟩
  refine C.exists_card_lt_of_region hK ⟨c, hcK⟩ (fun d => ?_) Lf fun x hx =>
    ⟨c, f, hf, C.core_subset_range c (hfr hx), C.agrees_of_side Lf c hε hside hf hfε
      fun x hx p => ?_⟩
  · rcases eq_or_ne d c with rfl | hne
    · exact .inl hcK
    rcases C.side_subset_or_disjoint hK d convex_univ fun x s _ h' => disjoint_left.1
      (C.pairwise_disjoint hne) (mem_range_self (x, s))
        (C.core_subset_range c (hfr h')) with h' | h'
    · exact .inl fun y hy => interior_subset (h' (by
        rw [univ_prod_univ, image_univ]; exact C.core_subset_range d hy))
    · rw [univ_prod_univ, image_univ] at h'
      exact .inr h'
  · refine (Labelling.extend_apply _ h₁ _ hx (C.apply_zero_mem_core c x) p (Path.refl _)
      fun _ => hx).trans ?_
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    rfl

end DualCurves

end Canon

end
