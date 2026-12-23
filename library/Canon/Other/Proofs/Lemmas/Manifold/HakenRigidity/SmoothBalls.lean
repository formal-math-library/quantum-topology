import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Smooth spheres in an irreducible manifold bound smooth balls

A bicollared sphere bounding a topological ball lies in an open set homeomorphic to space: the
ball with the outer half of the bicollar. In a smooth 3-manifold that homeomorphism can be made
smooth near the sphere, so by Alexander's theorem a smooth sphere in a closed irreducible smooth
3-manifold bounds a smooth ball.

## Main results

* `Canon.exists_isOpenEmbedding_of_boundsBall`
* `Canon.Chartwise.exists_collar_setOf_eq_zero`, `Canon.Chartwise.isTwoSided_setOf_eq_zero`: a
  compact regular level is a collared two-sided surface.
* `Canon.Chartwise.spheresBoundBalls_univ_of_isIrreducible`
-/

noncomputable section

open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The image of the closed ball is no neighbourhood of a point of its boundary sphere. -/
theorem range_notMem_nhds_of_norm_eq_one {N : Type*} [TopologicalSpace N]
    (hN : manifoldBoundary 3 N = ∅) {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    {p : closedBall (0 : E3) 1} (hp : ‖(p : E3)‖ = 1) : range f ∉ 𝓝 (f p) := by
  intro hn
  have : Nonempty (closedBall (0 : E3) 1) := ⟨p⟩
  obtain ⟨e, he⟩ : f p ∈ manifoldInterior 3 N := by simp [manifoldBoundary_eq_empty_iff.1 hN]
  set W := e.target ∩ e.symm ⁻¹' interior (range f)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm isOpen_interior
  have hfF : EqOn (f ∘ invFun f) id (range f) := fun y hy => invFun_eq hy
  have hinv : ContinuousOn (invFun f) (range f) :=
    hf.isInducing.continuousOn_iff.2 (continuousOn_id.congr hfF)
  let φ : E3 → E3 := fun v => ((invFun f (e.symm v) : closedBall (0 : E3) 1) : E3)
  have hφ : ContinuousOn φ W := continuous_subtype_val.comp_continuousOn
    (hinv.comp (e.continuousOn_symm.mono inter_subset_left) fun v hv => interior_subset hv.2)
  have hφi : InjOn φ W := fun a ha b hb h => e.symm.injOn ha.1 hb.1 (by
    exact ((hfF (interior_subset ha.2)).symm.trans (congrArg f (Subtype.ext h))).trans
      (hfF (interior_subset hb.2)))
  have hsub : φ '' W ⊆ ball (0 : E3) 1 := by
    rw [← interior_closedBall (0 : E3) one_ne_zero]
    exact interior_maximal (image_subset_iff.2 fun v _ => (invFun f (e.symm v)).2)
      (isOpen_image_of_continuousOn_injOn hW hφ hφi)
  have hmem : e (f p) ∈ W := ⟨e.map_source he, by
    rw [mem_preimage, e.left_inv he]; exact mem_interior_iff_mem_nhds.2 hn⟩
  have h : φ (e (f p)) = p := by
    simp [φ, e.left_inv he, leftInverse_invFun hf.injective p]
  have hlt := mem_ball_zero_iff.1 (hsub ⟨_, hmem, h⟩)
  rw [hp] at hlt
  exact lt_irrefl _ hlt

/-- A bicollared sphere that bounds a ball has a bicollar whose positive half avoids the ball. -/
theorem IsTwoSided.exists_outer_collar {N : Type*} [TopologicalSpace N] [T2Space N]
    (hN : manifoldBoundary 3 N = ∅) {Z : Set N} (hs : Nonempty (Z ≃ₜ sphere (0 : E3) 1))
    (h2 : IsTwoSided Z) {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    (hfZ : f '' {p | ‖(p : E3)‖ = 1} = Z) :
    ∃ d : Z × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding d ∧ (∀ z : Z, d (z, ⟨0, by simp⟩) = z) ∧
      ∀ q, 0 < (q.2 : ℝ) → d q ∉ range f := by
  obtain ⟨c, hc, hc0⟩ := h2
  obtain ⟨-, hZc⟩ := isCompact_and_isConnected_of_homeomorph hs
  have hint : ∀ y : N, y ∈ manifoldInterior 3 N := fun y =>
    (manifoldBoundary_eq_empty_iff.1 hN).symm ▸ mem_univ y
  have := isConnected_iff_connectedSpace.1 hZc
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E3) 1)
  have hFc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hFo : IsOpen (range f \ Z) := by
    let f₀ : ball (0 : E3) 1 → N := fun x => f ⟨x, ball_subset_closedBall x.2⟩
    have hX : ∀ x : ball (0 : E3) 1, x ∈ manifoldInterior 3 (ball (0 : E3) 1) := fun x => by
      have : Nonempty (ball (0 : E3) 1) := ⟨x⟩
      exact ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩
    have : range f₀ = range f \ Z := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨mem_range_self _, fun h => ?_⟩
        obtain ⟨q, hq, hqx⟩ := hfZ.superset h
        exact (mem_ball_zero_iff.1 x.2).ne
          (congrArg (fun r : closedBall (0 : E3) 1 => ‖(r : E3)‖) (hf.injective hqx) ▸ hq)
      · rintro ⟨⟨q, rfl⟩, hq⟩
        refine ⟨⟨q, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 q.2).lt_of_ne fun h => hq ?_)⟩,
          rfl⟩
        exact hfZ ▸ mem_image_of_mem f h
    rw [← this]
    exact (isOpenMap_of_injective_interior hX hint (hf.continuous.comp (by fun_prop))
      fun a b h => Subtype.ext (Subtype.mk.inj (hf.injective h))).isOpen_range
  have hc0' : ∀ q, (q.2 : ℝ) = 0 → c q = q.1 := fun q hq => by
    rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hq), hc0]
  have hcZ : ∀ q, c q ∈ Z → (q.2 : ℝ) = 0 := fun q hq => by
    simpa using (congrArg (fun r => (r.2 : ℝ)) (hc.injective (hc0 ⟨c q, hq⟩))).symm
  -- each half of the bicollar is inside the ball or outside it
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-1) 1 → (0 : ℝ) ∉ I →
      c '' {q | (q.2 : ℝ) ∈ I} ⊆ range f \ Z ∨ c '' {q | (q.2 : ℝ) ∈ I} ⊆ (range f)ᶜ := by
    intro I hI hIs hI0
    have hT : IsPreconnected ((Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' I) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hIs])
    have hP : IsPreconnected {q : Z × Ioo (-1 : ℝ) 1 | (q.2 : ℝ) ∈ I} := by
      have := (isPreconnected_univ (α := Z)).prod hT
      rwa [univ_prod] at this
    refine (hP.image c hc.continuous.continuousOn).subset_or_subset hFo hFc.isOpen_compl
      (disjoint_left.2 fun y hy h => h hy.1) ?_
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : c q ∈ range f
    exacts [.inl ⟨h, fun hZ => hI0 (hcZ q hZ ▸ hq)⟩, .inr h]
  rcases hside (Ioo 0 1) isPreconnected_Ioo (Ioo_subset_Ioo_left (by norm_num)) (by simp)
    with hp | hp
  · rcases hside (Ioo (-1) 0) isPreconnected_Ioo (Ioo_subset_Ioo_right zero_le_one) (by simp)
      with hn | hn
    · obtain ⟨z, hz⟩ := hZc.nonempty
      obtain ⟨p, hp1, hpz⟩ := hfZ.superset hz
      refine absurd (mem_of_superset (hc.isOpen_range.mem_nhds ?_) ?_)
        (range_notMem_nhds_of_norm_eq_one hN hf hp1)
      · exact hpz ▸ ⟨_, hc0 ⟨z, hz⟩⟩
      · rintro _ ⟨q, rfl⟩
        rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
        · exact (hn ⟨q, ⟨q.2.2.1, h⟩, rfl⟩).1
        · exact image_subset_range f _ (hfZ.superset (hc0' q h ▸ q.1.2))
        · exact (hp ⟨q, ⟨h, q.2.2.2⟩, rfl⟩).1
    · let r : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.neg ℝ).subtype fun t => by
        simp only [Homeomorph.coe_neg, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      refine ⟨c ∘ ((Homeomorph.refl Z).prodCongr r), hc.comp (Homeomorph.isOpenEmbedding _),
        fun z => ?_, fun q hq => hn ⟨(q.1, r q.2), ?_, rfl⟩⟩
      · exact hc0' _ (by simp [r])
      · have := q.2.2.2
        simp only [mem_Ioo, r]
        constructor <;> simp <;> linarith
  · exact ⟨c, hc, hc0, fun q hq => hp ⟨q, ⟨hq, q.2.2.2⟩, rfl⟩⟩

/-- A bicollared sphere that bounds a ball lies in an open set homeomorphic to space: the ball
with the outer half of the bicollar. -/
theorem exists_isOpenEmbedding_of_boundsBall {N : Type*} [TopologicalSpace N] [T2Space N]
    (hN : manifoldBoundary 3 N = ∅) {Z : Set N} (hs : Nonempty (Z ≃ₜ sphere (0 : E3) 1))
    (h2 : IsTwoSided Z) (hb : BoundsBall Z) :
    ∃ g : E3 → N, IsOpenEmbedding g ∧ Z ⊆ range g := by
  obtain ⟨f, hf, hfZ⟩ := hb
  obtain ⟨d, hd, hd0, hdout⟩ := h2.exists_outer_collar hN hs hf hfZ
  have hu : ∀ x : E3, 1 ≤ ‖x‖ → ‖(‖x‖⁻¹ • x)‖ = 1 := fun x hx =>
    norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (zero_lt_one.trans_le hx))
  have ht : ∀ x : E3, 1 ≤ ‖x‖ → 1 - ‖x‖⁻¹ ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    have h0 : 0 < ‖x‖⁻¹ := inv_pos.2 (zero_lt_one.trans_le hx)
    have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    exact ⟨by linarith, by linarith⟩
  let k : {x : E3 // 1 ≤ ‖x‖} → Z × Ioo (-1 : ℝ) 1 := fun x =>
    (⟨f ⟨‖x.1‖⁻¹ • x.1, mem_closedBall_zero_iff.2 (hu x x.2).le⟩,
      hfZ.subset (mem_image_of_mem f (hu x x.2))⟩, ⟨1 - ‖x.1‖⁻¹, ht x x.2⟩)
  have hk : Continuous k := by
    have h : Continuous fun x : {x : E3 // 1 ≤ ‖x‖} => ‖x.1‖⁻¹ :=
      (continuous_subtype_val.norm).inv₀ fun x => (zero_lt_one.trans_le x.2).ne'
    exact ((hf.continuous.comp ((h.smul continuous_subtype_val).subtype_mk _)).subtype_mk _).prodMk
      ((continuous_const.sub h).subtype_mk _)
  let g : E3 → N := fun x => if h : ‖x‖ ≤ 1 then f ⟨x, mem_closedBall_zero_iff.2 h⟩
    else d (k ⟨x, (not_le.1 h).le⟩)
  have hgk : ∀ x (h : 1 ≤ ‖x‖), g x = d (k ⟨x, h⟩) := fun x h => by
    by_cases h1 : ‖x‖ ≤ 1
    · have h0 : ‖x‖ = 1 := le_antisymm h1 h
      have hk1 : k ⟨x, h⟩ = (⟨f ⟨x, mem_closedBall_zero_iff.2 h1⟩,
          hfZ.subset (mem_image_of_mem f h0)⟩, ⟨0, by simp⟩) := by
        simp [k, h0]
      simp only [g, dif_pos h1, hk1, hd0]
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
        ((hd.continuous.comp hk).congr fun x => (hgk x x.2).symm)
  have hout : ∀ x : E3, 1 < ‖x‖ → g x ∉ range f := fun x hx => by
    rw [hgk x hx.le]
    exact hdout _ (sub_pos.2 (inv_lt_one_of_one_lt₀ hx))
  have hgi : Injective g := by
    intro x y hxy
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · simp only [g, dif_pos hx, dif_pos hy] at hxy
      exact Subtype.mk.inj (hf.injective hxy)
    · exact absurd (hxy ▸ by simp [g, hx]) (hout y (not_le.1 hy))
    · exact absurd (hxy ▸ by simp [g, hy]) (hout x (not_le.1 hx))
    · rw [hgk x (not_le.1 hx).le, hgk y (not_le.1 hy).le] at hxy
      have hk' := hd.injective hxy
      have hn : ‖x‖⁻¹ = ‖y‖⁻¹ := by
        have := congrArg (fun q : Z × Ioo (-1 : ℝ) 1 => (q.2 : ℝ)) hk'
        simpa [k] using this
      have hv := Subtype.mk.inj (hf.injective (Subtype.mk.inj (congrArg Prod.fst hk')))
      rw [hn] at hv
      exact smul_right_injective E3
        (inv_ne_zero (zero_lt_one.trans (not_le.1 hy)).ne') hv
  refine ⟨g, .of_continuous_injective_isOpenMap hgc hgi (isOpenMap_of_injective_interior
    (fun x => (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := E3)).symm ▸ mem_univ x)
    (fun y => (manifoldBoundary_eq_empty_iff.1 hN).symm ▸ mem_univ y) hgc hgi), ?_⟩
  intro z hz
  obtain ⟨p, -, hpz⟩ := hfZ.superset hz
  exact ⟨p, by simp [g, mem_closedBall_zero_iff.1 p.2, hpz]⟩

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A regular function stays regular on an open submanifold. -/
theorem mfderiv_comp_val_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {O : Opens X} {x : O}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : O => f z) x ≠ 0 := by
  intro h0
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : O => f z) x = _ := mfderiv_comp x hf
    (contMDiff_subtype_val (I := 𝓡 3) (n := 1) |>.contMDiffAt.mdifferentiableAt one_ne_zero)
  refine h (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) O x).surjective v
  exact DFunLike.congr_fun (hcomp.symm.trans h0) w

/-- A compact regular zero set of a function on an open set of an oriented 3-manifold is a closed
oriented surface with a smooth collar. -/
theorem exists_collar_setOf_eq_zero (o : ManifoldOrientation (𝓡 3) N) {U : Set N} {f : N → ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hZ : IsCompact {x | x ∈ U ∧ f x = 0}) :
    ∃ (S : ClosedOrientedManifold 2) (c : S.carrier × ℝ → N),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧ Injective c ∧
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
    mfderiv_comp_val_ne_zero ((hf.contMDiffAt (hU.mem_nhds (hOU x))).mdifferentiableAt (by simp))
      (hreg x (hOU x) hx)
  have hband : IsCompact {x : O | |g x| ≤ b} := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    have : Subtype.val '' {x : O | |g x| ≤ b} = K ∩ (abs ∘ f) ⁻¹' Iic b := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨interior_subset x.2, hx⟩
      · rintro ⟨hy, hyb⟩
        exact ⟨⟨y, by_contra fun h => (hbK y ⟨hy, h⟩).not_ge hyb⟩, hyb, rfl⟩
    refine Eq.mpr (congrArg IsCompact this) ?_
    exact hK.of_isClosed_subset ((hf.continuousOn.mono hKU).abs.preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨m⟩ := nonempty_levelModel_of_isCompact (o.restrict O) hg hgr hb hband
  refine ⟨m.surface, fun q => m.collar q,
    fun q => (m.isLocalDiffeomorph q).comp (K := 𝓡 3) (P := N) (O.isLocalDiffeomorph_val _),
    Subtype.val_injective.comp m.injective, ?_⟩
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨hOU _, (m.zero_iff p 0).2 rfl⟩
  · rintro hy
    obtain ⟨⟨p, t⟩, hp⟩ := m.zeros_subset (show g ⟨y, hZK hy⟩ = 0 from hy.2)
    obtain rfl := (m.zero_iff p t).1 (hp ▸ hy.2)
    exact ⟨p, congrArg Subtype.val hp⟩

/-- A compact regular zero set of a function on an open set of an oriented 3-manifold is
two-sided. -/
theorem isTwoSided_setOf_eq_zero (o : ManifoldOrientation (𝓡 3) N) {U : Set N} {f : N → ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hZ : IsCompact {x | x ∈ U ∧ f x = 0}) : IsTwoSided {x | x ∈ U ∧ f x = 0} := by
  obtain ⟨S, c, hc, hci, hc0⟩ := exists_collar_setOf_eq_zero o hU hf hreg hZ
  have hco : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isOpenMap
  let φ : S.carrier ≃ₜ {x | x ∈ U ∧ f x = 0} := (hco.isEmbedding.comp
    (isEmbedding_prodMkLeft 0)).toHomeomorph.trans (Homeomorph.setCongr hc0)
  refine ⟨fun q => c (φ.symm q.1, q.2), hco.comp (φ.symm.isOpenEmbedding.prodMap
    isOpen_Ioo.isOpenEmbedding_subtypeVal), fun z => ?_⟩
  exact congrArg Subtype.val (φ.apply_symm_apply z)

/-- In an irreducible oriented smooth 3-manifold without boundary every smooth sphere bounds a
smooth ball. -/
theorem spheresBoundBalls_univ_of_isIrreducible (o : ManifoldOrientation (𝓡 3) N)
    (hirr : IsIrreducible N) : SpheresBoundBalls (univ : Set N) := by
  intro U f hU hf hreg _ hs
  set Z := {x | x ∈ U ∧ f x = 0}
  have hZc := (isCompact_and_isConnected_of_homeomorph hs).1
  obtain ⟨g, hg, hZg⟩ := exists_isOpenEmbedding_of_boundsBall
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) hs
    (isTwoSided_setOf_eq_zero o hU hf hreg hZc)
    (hirr.2 Z hs (isTwoSided_setOf_eq_zero o hU hf hreg hZc))
  -- the open embedding is made smooth over a large ball
  let e := hg.toOpenPartialHomeomorph g
  have hpre : IsCompact (g ⁻¹' Z) := hg.isInducing.isCompact_preimage' hZc hZg
  obtain ⟨R, hR, hRZ⟩ := hpre.isBounded.subset_ball_lt 0 0
  obtain ⟨τ, -, hdist, hτ⟩ := Smoothing.exists_regular_near Smoothing.handleStraightens e
    (isCompact_closedBall (0 : E3) (R + 2)) (fun x _ => by simp [e]) one_pos
  have hh : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (e ∘ τ) (ball 0 (R + 2)) :=
    fun x => hτ (ball_subset_closedBall x.2)
  have hi : Injective (e ∘ τ) := by simpa [e] using hg.injective.comp τ.injective
  let Ψ := hh.toPartialDiffeomorphOfInjOn hi.injOn isOpen_ball
  let u : OpenPartialHomeomorph E3 E3 := OpenPartialHomeomorph.univBall (0 : E3) (R + 2)
  let φ : OpenPartialHomeomorph N E3 :=
    Ψ.toOpenPartialHomeomorph.symm.trans u.symm
  have hRp : 0 < R + 2 := by linarith
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball (0 : E3) (R + 2) := OpenPartialHomeomorph.univBall_target _ hRp
  have hsrc : φ.source = (e ∘ τ) '' ball 0 (R + 2) := by
    ext y
    refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
    show Ψ.toOpenPartialHomeomorph.symm y ∈ u.target
    rw [hut]
    exact Ψ.toOpenPartialHomeomorph.map_target hy
  have ht : φ.target = univ := by
    refine eq_univ_of_forall fun y => ⟨show y ∈ u.source from hus.symm ▸ mem_univ y, ?_⟩
    show u y ∈ ball (0 : E3) (R + 2)
    exact hut ▸ u.map_source (hus.symm ▸ mem_univ y)
  have hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source :=
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      (Ψ.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => by
        rw [mem_preimage, ← hut]; exact hy.2)
  have hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target :=
    hh.contMDiffOn.comp OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun y _ => hut ▸ u.map_source (hus.symm ▸ mem_univ y)
  have hZφ : Z ⊆ φ.source := fun z hz => by
    obtain ⟨y, rfl⟩ := hZg hz
    rw [hsrc]
    refine ⟨τ.symm y, mem_ball_zero_iff.2 ?_, by simp [e]⟩
    have h1 := hdist (τ.symm y)
    rw [τ.apply_symm_apply, dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (τ.symm y) y
    linarith [mem_ball_zero_iff.1 (hRZ hz), norm_sub_rev y (τ.symm y)]
  obtain ⟨Φ, h1, h2, h3, -, h5⟩ :=
    IsLevelSphere.exists_chart ⟨hs, U, f, hU, hf, hreg, rfl⟩ hφ hφ' ht hZφ
  exact ⟨Φ, h1, h2, h3, h5, subset_univ _⟩

end Chartwise

end Canon
