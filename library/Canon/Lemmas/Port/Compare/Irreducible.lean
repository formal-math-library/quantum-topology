/-
Irreducible open sets and smooth spheres bounding smooth balls.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.LevelModel
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere
import Canon.Lemmas.Port.Manifold.Chartwise.SideExtension.Basic
import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Smoothing.RegularOnCompact
import Canon.Lemmas.Port.Manifold.Smoothing.Straightening
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Manifold3.Irreducible

/-!
# Smooth spheres in irreducible open sets

`Manifold3.IsIrreducible` asks a topological ball of every bicollared sphere, while
`Port.Chartwise.SpheresBoundBalls` asks a smooth ball of every smooth sphere.  A smooth sphere in
an irreducible open subset of an oriented smooth 3-manifold has a collar there, so it lies in an
open subset homeomorphic to space, the ball with the outer half of the collar; that homeomorphism
can be made smooth over a large ball, and there the sphere bounds a smooth ball.

## Main results

* `Port.exists_space_around_of_collar`
* `Port.Chartwise.spheresBoundBalls_of_isIrreducible`
-/

noncomputable section

open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Port

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

omit [T2Space M] in
/-- A closed ball in a 3-manifold without boundary is no neighbourhood of a point of its rim. -/
theorem range_ball_notMem_nhds {f : closedBall (0 : E3) 1 → M} (hf : IsEmbedding f)
    {p : closedBall (0 : E3) 1} (hp : ‖(p : E3)‖ = 1) : range f ∉ 𝓝 (f p) := by
  intro hn
  obtain ⟨W, hWf, hW, hpW⟩ := mem_nhds_iff.1 hn
  set φ := chartAt E3 (f p)
  set V := φ.target ∩ φ.symm ⁻¹' W
  have hV : IsOpen V := φ.symm.isOpen_inter_preimage hW
  classical
  let ψ := hf.toHomeomorph
  let g : E3 → E3 := fun y =>
    if h : φ.symm y ∈ range f then (ψ.symm ⟨φ.symm y, h⟩ : E3) else 0
  have hgf : ∀ y ∈ V, ∃ q : closedBall (0 : E3) 1, f q = φ.symm y ∧ g y = q := fun y hy => by
    refine ⟨ψ.symm ⟨φ.symm y, hWf hy.2⟩, ?_, dif_pos (hWf hy.2)⟩
    exact congrArg Subtype.val (ψ.apply_symm_apply _)
  have hgc : ContinuousOn g V := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (ψ.symm.continuous.comp
      ((φ.continuousOn_symm.comp_continuous continuous_subtype_val fun y : V => y.2.1).subtype_mk
        fun y : V => hWf y.2.2))).congr fun y => ?_
    simp only [domRestrict, comp_apply, g]
    rw [dif_pos (hWf y.2.2)]
  have hgi : InjOn g V := fun a ha b hb h => by
    obtain ⟨q, hq, hqa⟩ := hgf a ha
    obtain ⟨r, hr, hrb⟩ := hgf b hb
    obtain rfl : q = r := Subtype.ext (hqa.symm.trans (h.trans hrb))
    exact φ.symm.injOn ha.1 hb.1 (hq.symm.trans hr)
  have hpt : φ (f p) ∈ V := ⟨φ.map_source (mem_chart_source _ _), by
    simpa [φ.left_inv (mem_chart_source E3 (f p)), φ] using hpW⟩
  have hgp : g (φ (f p)) = (p : E3) := by
    obtain ⟨q, hq, hqa⟩ := hgf _ hpt
    rw [φ.left_inv (mem_chart_source E3 (f p))] at hq
    rw [hqa, hf.injective hq]
  have hball : closedBall (0 : E3) 1 ∈ 𝓝 (p : E3) := by
    refine mem_of_superset ((Brouwer.isOpen_image_of_injOn hV hgc hgi).mem_nhds
      ⟨_, hpt, hgp⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, -, hq⟩ := hgf y hy
    exact hq ▸ q.2
  have hray : Tendsto (fun t : ℝ => t • (p : E3)) (𝓝 1) (𝓝 (p : E3)) :=
    (show Continuous fun t : ℝ => t • (p : E3) by fun_prop).tendsto' 1 _ (one_smul ℝ _)
  obtain ⟨t, ht, ht1⟩ := ((hray.eventually hball).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))) |>.and self_mem_nhdsWithin).exists
  have h1 : (1 : ℝ) < t := ht1
  have h2 : t • (p : E3) ∈ closedBall (0 : E3) 1 := ht
  rw [mem_closedBall_zero_iff, norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith)] at h2
  linarith

/-- **Space around a sphere.**  A collared sphere which is the rim of a ball with open inside lies
in an open subset homeomorphic to space: the ball with the outer half of the collar. -/
theorem exists_space_around_of_collar {c : sphere (0 : E3) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (hb : Manifold3.BoundsBall (range fun v => c (v, 0))) :
    ∃ g : E3 → M, IsOpenEmbedding g ∧ (range fun v => c (v, 0)) ⊆ range g := by
  classical
  obtain ⟨f, hf, hI, hrim⟩ := hb
  set I := f '' {x | ‖(x : E3)‖ < 1}
  set Z := range fun v => c (v, 0)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hIZ : ∀ y ∈ range f, y ∈ I ∨ y ∈ Z := by
    rintro _ ⟨x, rfl⟩
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
    · exact Or.inl (mem_image_of_mem f hx)
    · exact Or.inr (hrim.subset (mem_image_of_mem f hx))
  -- each half of the collar is inside or outside
  have hside : ∀ T : Set ℝ, IsPreconnected T → (0 : ℝ) ∉ T →
      c '' (univ ×ˢ T) ⊆ I ∨ c '' (univ ×ˢ T) ⊆ (range f)ᶜ := by
    intro T hT h0
    have hconn : IsPreconnected (c '' (univ ×ˢ T)) := by
      have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := E3) (by
        rw [← Module.finrank_eq_rank ℝ E3, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
      exact (isPreconnected_univ.prod hT).image c hc.continuous.continuousOn
    refine hconn.subset_or_subset hI hcl.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (image_subset_range f _ hy)) fun y hy => ?_
    by_cases hyf : y ∈ range f
    · refine Or.inl ((hIZ y hyf).resolve_right ?_)
      obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      rintro ⟨w, hw⟩
      have hw' : (w, (0 : ℝ)) = (v, t) := hc.injective hw
      exact h0 ((Prod.mk.inj hw').2.symm ▸ ht)
    · exact Or.inr hyf
  -- one half is outside
  obtain ⟨σ, hσ, hout⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v t, 0 < t → c (v, σ * t) ∉ range f := by
    rcases hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp
    swap
    · exact ⟨1, one_ne_zero, fun v t ht => hp ⟨(v, 1 * t), ⟨trivial, by simpa using ht⟩, rfl⟩⟩
    rcases hside (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
    swap
    · exact ⟨-1, by norm_num, fun v t ht =>
        hn ⟨(v, -1 * t), ⟨trivial, by simpa using ht⟩, rfl⟩⟩
    obtain ⟨v, hv⟩ : (sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨p, hp1, hpz⟩ := hrim.superset ⟨⟨v, hv⟩, rfl⟩
    refine absurd (mem_of_superset (hc.isOpen_range.mem_nhds ⟨_, rfl⟩) ?_)
      (hpz ▸ range_ball_notMem_nhds hf hp1)
    rintro _ ⟨⟨w, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact image_subset_range f _ (hn ⟨(w, t), ⟨trivial, h⟩, rfl⟩)
    · subst h
      exact image_subset_range f _ (hrim.superset ⟨w, rfl⟩)
    · exact image_subset_range f _ (hp ⟨(w, t), ⟨trivial, h⟩, rfl⟩)
  -- the rim read on the sphere
  have hc0 : IsEmbedding fun v : sphere (0 : E3) 1 => c (v, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hu : ∀ x : E3, 1 ≤ ‖x‖ → ‖(‖x‖⁻¹ • x)‖ = 1 := fun x hx =>
    norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (zero_lt_one.trans_le hx))
  let ψ := hc0.toHomeomorph
  let k : {x : E3 // 1 ≤ ‖x‖} → sphere (0 : E3) 1 × ℝ := fun x =>
    (ψ.symm ⟨f ⟨‖x.1‖⁻¹ • x.1, mem_closedBall_zero_iff.2 (hu x x.2).le⟩,
      hrim.subset (mem_image_of_mem f (hu x x.2))⟩, σ * (1 - ‖x.1‖⁻¹))
  have hk : Continuous k := by
    have h : Continuous fun x : {x : E3 // 1 ≤ ‖x‖} => ‖x.1‖⁻¹ :=
      (continuous_subtype_val.norm).inv₀ fun x => (zero_lt_one.trans_le x.2).ne'
    exact (ψ.symm.continuous.comp
      ((hf.continuous.comp ((h.smul continuous_subtype_val).subtype_mk _)).subtype_mk _)).prodMk
      (continuous_const.mul (continuous_const.sub h))
  let g : E3 → M := fun x => if h : ‖x‖ ≤ 1 then f ⟨x, mem_closedBall_zero_iff.2 h⟩
    else c (k ⟨x, (not_le.1 h).le⟩)
  have hgk : ∀ x (h : 1 ≤ ‖x‖), g x = c (k ⟨x, h⟩) := fun x h => by
    by_cases h1 : ‖x‖ ≤ 1
    · have h0 : ‖x‖ = 1 := le_antisymm h1 h
      have hv : c ((k ⟨x, h⟩).1, 0) = f ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (hu x h).le⟩ :=
        congrArg Subtype.val (ψ.apply_symm_apply _)
      have hk2 : k ⟨x, h⟩ = ((k ⟨x, h⟩).1, 0) := Prod.ext rfl (by simp [k, h0])
      rw [hk2, hv]
      simp only [g, dif_pos h1]
      exact congrArg f (Subtype.ext (by simp [h0]))
    · simp [g, h1]
  have hgc : Continuous g := by
    rw [← continuousOn_univ,
      show (univ : Set E3) = {x | ‖x‖ ≤ 1} ∪ {x | 1 ≤ ‖x‖} from
        (eq_univ_of_forall fun x => le_total ‖x‖ 1).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    · exact continuousOn_iff_continuous_domRestrict.2
        ((hf.continuous.comp (continuous_subtype_val.subtype_mk fun x =>
          mem_closedBall_zero_iff.2 x.2)).congr fun x => by
            simp [g, domRestrict, show ‖(x : E3)‖ ≤ 1 from x.2])
    · exact continuousOn_iff_continuous_domRestrict.2
        ((hc.continuous.comp hk).congr fun x => (hgk x x.2).symm)
  have houtg : ∀ x : E3, 1 < ‖x‖ → g x ∉ range f := fun x hx => by
    rw [hgk x hx.le]
    exact hout _ _ (sub_pos.2 (inv_lt_one_of_one_lt₀ hx))
  have hgi : Injective g := by
    intro x y hxy
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · simp only [g, dif_pos hx, dif_pos hy] at hxy
      exact Subtype.mk.inj (hf.injective hxy)
    · exact absurd (hxy ▸ by simp [g, hx]) (houtg y (not_le.1 hy))
    · exact absurd (hxy ▸ by simp [g, hy]) (houtg x (not_le.1 hx))
    · rw [hgk x (not_le.1 hx).le, hgk y (not_le.1 hy).le] at hxy
      have hk' := hc.injective hxy
      have hn : ‖x‖⁻¹ = ‖y‖⁻¹ := by
        have := congrArg Prod.snd hk'
        simpa [k, hσ] using this
      have hv := Subtype.mk.inj (hf.injective
        (Subtype.mk.inj (ψ.symm.injective (congrArg Prod.fst hk'))))
      rw [hn] at hv
      exact smul_right_injective E3 (inv_ne_zero (zero_lt_one.trans (not_le.1 hy)).ne') hv
  refine ⟨g, .of_continuous_injective_isOpenMap hgc hgi
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts
      (fun x => ⟨chartAt E3 x, mem_chart_source _ x⟩)
      (fun y => ⟨chartAt E3 y, mem_chart_source _ y⟩) hgc hgi), fun z hz => ?_⟩
  obtain ⟨p, -, hpz⟩ := hrim.superset hz
  exact ⟨p, by simp [g, mem_closedBall_zero_iff.1 p.2, hpz]⟩

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A regular function stays regular on an open submanifold. -/
theorem mfderiv_comp_opens_val_ne_zero {f : N → ℝ} {O : Opens N} {x : O}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : O => f z) x ≠ 0 := by
  intro h0
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : O => f z) x = _ := mfderiv_comp x hf
    (contMDiff_subtype_val (I := 𝓡 3) (n := 1) |>.contMDiffAt.mdifferentiableAt one_ne_zero)
  refine h (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) O x).surjective v
  exact DFunLike.congr_fun (hcomp.symm.trans h0) w

/-- A compact regular zero set of a function on an open set of an oriented 3-manifold is a closed
surface with a collar in that open set. -/
theorem exists_collar_of_regular_zeros (o : ManifoldOrientation (𝓡 3) N) {U : Set N} {f : N → ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hZ : IsCompact {x | x ∈ U ∧ f x = 0}) :
    ∃ (S : ClosedOrientedManifold 2) (c : S.carrier × ℝ → N), IsOpenEmbedding c ∧ range c ⊆ U ∧
      range (fun p => c (p, 0)) = {x | x ∈ U ∧ f x = 0} := by
  set Z := {x | x ∈ U ∧ f x = 0}
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between hZ hU fun x hx => hx.1
  -- the function is away from zero on the frontier of a compact neighbourhood
  obtain ⟨b, hb, hbK⟩ : ∃ b > 0, ∀ x ∈ K \ interior K, b < |f x| := by
    rcases (K \ interior K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (by simp [h])⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hK.diff isOpen_interior).exists_isMinOn h
        (hf.continuousOn.mono (sdiff_subset.trans hKU)).abs
      have h0 : 0 < |f x₀| := abs_pos.2 fun e => hx₀.2 (hZK ⟨hKU hx₀.1, e⟩)
      exact ⟨|f x₀| / 2, by linarith, fun x hx => by linarith [isMinOn_iff.1 hmin x hx]⟩
  let O : Opens N := ⟨interior K, isOpen_interior⟩
  have hOU : ∀ x : O, (x : N) ∈ U := fun x => hKU (interior_subset x.2)
  let g : O → ℝ := fun x => f x
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun x =>
    (hf.contMDiffAt (hU.mem_nhds (hOU x))).comp x contMDiff_subtype_val.contMDiffAt
  have hgr : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx =>
    mfderiv_comp_opens_val_ne_zero
      ((hf.contMDiffAt (hU.mem_nhds (hOU x))).mdifferentiableAt (by simp)) (hreg x (hOU x) hx)
  have hband : IsCompact {x : O | |g x| ≤ b} := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' {x : O | |g x| ≤ b} = K ∩ (abs ∘ f) ⁻¹' Iic b := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨interior_subset x.2, hx⟩
      · rintro ⟨hy, hyb⟩
        exact ⟨⟨y, by_contra fun h => (hbK y ⟨hy, h⟩).not_ge hyb⟩, hyb, rfl⟩
    refine Eq.mpr (congrArg IsCompact himg) ?_
    exact hK.of_isClosed_subset ((hf.continuousOn.mono hKU).abs.preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨m⟩ := nonempty_levelModel_of_isCompact (o.restrict O) hg hgr hb hband
  refine ⟨m.surface, fun q => m.collar q, O.isOpen.isOpenEmbedding_subtypeVal.comp
    (.of_continuous_injective_isOpenMap m.isLocalDiffeomorph.contMDiff.continuous m.injective
      m.isLocalDiffeomorph.isOpenMap), range_subset_iff.2 fun q => hOU _, ?_⟩
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨hOU _, (m.zero_iff p 0).2 rfl⟩
  · rintro hy
    obtain ⟨⟨p, t⟩, hp⟩ := m.zeros_subset (show g ⟨y, hZK hy⟩ = 0 from hy.2)
    obtain rfl := (m.zero_iff p t).1 (hp ▸ hy.2)
    exact ⟨p, congrArg Subtype.val hp⟩

/-- **Smooth spheres in irreducible open sets bound smooth balls.**  In an open subset of an
oriented smooth 3-manifold in which every bicollared sphere bounds a topological ball, every
smooth sphere bounds a smooth ball. -/
theorem spheresBoundBalls_of_isIrreducible (o : ManifoldOrientation (𝓡 3) N) {O : Set N}
    (hO : IsOpen O) (hirr : Manifold3.IsIrreducible O) : SpheresBoundBalls O := by
  intro U f hU hf hreg hsub hs
  set Z := {x | x ∈ U ∧ f x = 0}
  obtain ⟨e⟩ := hs
  have hZc := (isCompact_and_isConnected_of_homeomorph ⟨e⟩).1
  have hZ' : {x | x ∈ U ∩ O ∧ f x = 0} = Z :=
    Subset.antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, hsub hx⟩, hx.2⟩
  obtain ⟨S, c, hc, hcU, hc0⟩ := exists_collar_of_regular_zeros o (hU.inter hO)
    (hf.mono inter_subset_left) (fun x hx => hreg x hx.1) (by rw [hZ']; exact hZc)
  rw [hZ'] at hc0
  -- the collar in the open set, over the round sphere
  let φ : S.carrier ≃ₜ Z :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans (Homeomorph.setCongr hc0)
  let c' : sphere (0 : E3) 1 × ℝ → O := fun q =>
    ⟨c (φ.symm (e.symm q.1), q.2), (hcU ⟨_, rfl⟩).2⟩
  have hval : IsOpenEmbedding (Subtype.val : O → N) := hO.isOpenEmbedding_subtypeVal
  have hc' : IsOpenEmbedding c' := by
    refine IsOpenEmbedding.of_comp c' hval ?_
    exact hc.comp ((e.symm.trans φ.symm).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  obtain ⟨g₀, hg₀, hZg₀⟩ := exists_space_around_of_collar (M := (⟨O, hO⟩ : Opens N))
    hc' (hirr c' hc')
  let g : E3 → N := fun x => (g₀ x : N)
  have hg : IsOpenEmbedding g := hval.comp hg₀
  have hgO : range g ⊆ O := range_subset_iff.2 fun x => (g₀ x).2
  have hZg : Z ⊆ range g := fun z hz => by
    have h0 : (c' (e ⟨z, hz⟩, 0) : N) = z := by
      show c (φ.symm (e.symm (e ⟨z, hz⟩)), 0) = z
      rw [e.symm_apply_apply]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
    obtain ⟨x, hx⟩ := hZg₀ ⟨e ⟨z, hz⟩, rfl⟩
    exact ⟨x, (congrArg Subtype.val hx).trans h0⟩
  -- the open embedding is made smooth over a large ball
  let E := hg.toOpenPartialHomeomorph g
  obtain ⟨R, hR, hRZ⟩ := (hg.isInducing.isCompact_preimage' hZc hZg).isBounded.subset_ball_lt 0 0
  obtain ⟨τ, -, hdist, hτ⟩ := Smoothing.exists_regular_near Smoothing.handleStraightens E
    (isCompact_closedBall (0 : E3) (R + 2)) (fun x _ => by simp [E]) one_pos
  have hh : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (E ∘ τ) (ball 0 (R + 2)) :=
    fun x => hτ (ball_subset_closedBall x.2)
  have hi : Injective (E ∘ τ) := by simpa [E] using hg.injective.comp τ.injective
  let Ψ := hh.toPartialDiffeomorphOfInjOn' hi.injOn isOpen_ball
  let u : OpenPartialHomeomorph E3 E3 := OpenPartialHomeomorph.univBall (0 : E3) (R + 2)
  let χ : OpenPartialHomeomorph N E3 := Ψ.toOpenPartialHomeomorph.symm.trans u.symm
  have hRp : 0 < R + 2 := by linarith
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball (0 : E3) (R + 2) := OpenPartialHomeomorph.univBall_target _ hRp
  have hsrc : χ.source = (E ∘ τ) '' ball 0 (R + 2) := by
    ext y
    refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
    show Ψ.toOpenPartialHomeomorph.symm y ∈ u.target
    rw [hut]
    exact Ψ.toOpenPartialHomeomorph.map_target hy
  have ht : χ.target = univ := by
    refine eq_univ_of_forall fun y => ⟨show y ∈ u.source from hus.symm ▸ mem_univ y, ?_⟩
    show u y ∈ ball (0 : E3) (R + 2)
    exact hut ▸ u.map_source (hus.symm ▸ mem_univ y)
  have hχ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ χ.source :=
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      (Ψ.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => by
        rw [mem_preimage, ← hut]; exact hy.2)
  have hχ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ.symm χ.target :=
    hh.contMDiffOn.comp OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun y _ => hut ▸ u.map_source (hus.symm ▸ mem_univ y)
  have hZχ : Z ⊆ χ.source := fun z hz => by
    obtain ⟨y, rfl⟩ := hZg hz
    rw [hsrc]
    refine ⟨τ.symm y, mem_ball_zero_iff.2 ?_, by simp [E]⟩
    have h1 := hdist (τ.symm y)
    rw [τ.apply_symm_apply, dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (τ.symm y) y
    linarith [mem_ball_zero_iff.1 (hRZ hz), norm_sub_rev y (τ.symm y)]
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    IsLevelSphere.exists_chart ⟨⟨e⟩, U, f, hU, hf, hreg, rfl⟩ hχ hχ' ht hZχ
  refine ⟨Φ, h1, h2, h3, h5, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  have hy : Φ.symm y ∈ χ.source := h4 ▸ Φ.map_target (h3 ▸ mem_univ y)
  rw [hsrc] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact hgO ⟨τ x, by rw [← hx]; simp [E]⟩

end Chartwise

end Port
