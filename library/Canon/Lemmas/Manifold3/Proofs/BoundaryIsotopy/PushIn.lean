/-
Pushing a 3-manifold into its interior without changing the sign of a function.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Links2.Proofs.Collar.SurfaceCollar
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar

/-!
# Pushing a manifold into its interior

A compact 3-manifold with boundary is pushed into its interior along the lines of a collar. If a
function is regular along the boundary where it vanishes, the collar can be chosen so that the push
keeps its sign.

## Main results

* `Manifold3.exists_collar_sign`: the collar.
* `Manifold3.exists_pushIn`: the push.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The boundary of a 3-manifold is a surface, with the restricted charts. -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  BoundaryChart.boundaryChartedSpace 3 M

/-- A function that is regular along the boundary where it vanishes has the same sign along the
lines of a collar. -/
theorem exists_collar_sign [T2Space M] [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ q, f q = 0 → ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v) :
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧
      ∀ q, SignType.sign (f (c q)) = SignType.sign (f q.2) := by
  obtain ⟨c, ρ, τ, -, hc, -⟩ := Canon.IsSmoothTwoSidedSurface.exists_boundaryCollar
    (S := {q | f q = 0}) (isClosed_singleton.preimage hf.continuous) isOpen_univ hf.contMDiffOn
    (by simp) fun q hq => (hreg q hq).imp fun v hv => ⟨hv.1, hv.2.ne'⟩
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze one_pos
  have hκ0 : κ 0 = 0 := hκid 0 (by norm_num)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M :=
    Prod.map (halfLineMap κ) id
  have hsq : ∀ q, halfLineCoord (sq q).1 < 1 := fun q => by
    show halfLineCoord (halfLineMap κ q.1) < 1
    rw [halfLineCoord_map (hκn _ (halfLineCoord_nonneg _))]
    exact hκlt _
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞
      (Published2.Links.Collar.cylinder c ∘ sq) := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd
      hκ0).prodMap (Diffeomorph.refl (𝓡 2) ((𝓡∂ 3).boundary M) ∞).isLocalDiffeomorph) q)
      (Published2.Links.Collar.isLocalDiffeomorphAt_cylinder hc (hsq q))
  have hsq0 : ∀ y : (𝓡∂ 3).boundary M, sq (halfLineMk 0, y) = (halfLineMk 0, y) := fun y =>
    prodMap_halfLineMap_of_eq (by simp [hκ0])
  have h0 : ∀ y, (Published2.Links.Collar.cylinder c ∘ sq) (halfLineMk 0, y) = y := fun y => by
    have h1 : Published2.Links.Collar.toIco (halfLineMk 0) = ⟨0, by simp⟩ :=
      Subtype.ext ((Published2.Links.Collar.coe_toIco (by simp)).trans (by simp))
    rw [comp_apply, hsq0]
    show c (_, Published2.Links.Collar.toIco (halfLineMk 0)) = y
    rw [h1]
    exact hc.apply_zero _
  refine ⟨_, hloc, fun p q h => injective_prodMap_halfLineMap hκmono hκ0 ?_, h0, fun q => ?_⟩
  · show sq p = sq q
    rw [← Published2.Links.Collar.coordinates_apply hc p.2 (hsq p),
      ← Published2.Links.Collar.coordinates_apply hc p.2 (hsq q)]
    exact congrArg _ h
  · set C := Published2.Links.Collar.cylinder c ∘ sq
    have hz : ∀ q, f (C q) = 0 ↔ f q.2 = 0 := fun q => hc.mem_iff _
    let g : ℝ → ℝ := fun t => f (C (halfLineMk t, q.2))
    have hg : Continuous g := hf.continuous.comp (hloc.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
    have hg0 : g 0 = f q.2 := congrArg f (h0 q.2)
    have hgq : g (halfLineCoord q.1) = f (C q) := by simp only [g, halfLineMk_coord, Prod.mk.eta]
    have key : ∀ a b, g a ≤ 0 → 0 ≤ g b → f q.2 = 0 := fun a b ha hb => by
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨a, ha⟩ ⟨b, hb⟩
      exact (hz (halfLineMk t, q.2)).1 ht
    rcases lt_trichotomy (f q.2) 0 with h | h | h
    · rw [sign_neg h, sign_neg (not_le.1 fun h' => h.ne (key 0 _ (hg0.trans_le h.le)
        (h'.trans_eq hgq.symm)))]
    · rw [h, (hz q).2 h]
    · rw [sign_pos h, sign_pos (not_le.1 fun h' => h.ne' (key _ 0 (hgq.trans_le h')
        (h.le.trans_eq hg0.symm)))]

/-- A map of the half line with positive speed gives an immersion of a product. -/
theorem injective_mfderiv_prodMap_halfLineMap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (hd : ∀ t, 0 < deriv φ t) (q : EuclideanHalfSpace 1 × N) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (halfLineMap φ) (id : N → N)) q) := by
  have hP : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (halfLineMap φ) (id : N → N)) q :=
    ((contMDiff_halfLineMap hφ h0).prodMap contMDiff_id).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (Prod.map (halfLineMap φ) (id : N → N)) q
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  have h1 := ((hasMFDerivAt_halfLineCoord (halfLineMap φ q.1)).comp q
    ((hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) _).comp q hP.hasMFDerivAt))
  have h2 := ((hφ.differentiable (by simp)) _).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q
    ((hasMFDerivAt_halfLineCoord q.1).comp q (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) q))
  have h3 : (D v).1 0 = v.1 0 * deriv φ (halfLineCoord q.1) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun p => halfLineCoord_map (h0 _ (halfLineCoord_nonneg p.1))))) v
  have h4 : (D v).2 = v.2 := DFunLike.congr_fun (hasMFDerivAt_unique
    ((hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) (Prod.map (halfLineMap φ) (id : N → N) q)).comp q
      hP.hasMFDerivAt) (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) q)) v
  rw [hv] at h3 h4
  refine Prod.ext (PiLp.ext fun j => ?_) h4.symm
  rw [Subsingleton.elim j 0]
  exact (mul_eq_zero.1 h3.symm).resolve_right (hd _).ne'

/-- **Pushing a manifold into itself.**  A compact 3-manifold is pushed off its boundary by a smooth
embedding that keeps the sign of a function that is regular along the boundary where it vanishes. -/
theorem exists_pushIn [T2Space M] [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ q, f q = 0 → ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v) :
    ∃ (e : M → M) (τ : M → ℝ), ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e ∧ Injective e ∧
      (∀ p, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) e p)) ∧ (∀ p, (𝓡∂ 3).IsInteriorPoint (e p)) ∧
      (∀ p, SignType.sign (f (e p)) = SignType.sign (f p)) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ q, q ∈ range e ↔ 0 ≤ τ q) ∧
      (∀ p, τ (e p) = 0 ↔ p ∈ (𝓡∂ 3).boundary M) ∧
      ∀ p ∈ (𝓡∂ 3).boundary M, ∃ v : EuclideanSpace ℝ (Fin 3),
        (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (e p) v ∧
        (f p = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e p) v = (0 : ℝ)) := by
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hci, hc0, hcf⟩ := exists_collar_sign hf hreg
  obtain ⟨Φ, hmono, hd, hΦ0, hΦ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  have hΦ : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦz : Φ 0 = 1 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hΦg : ∀ t, 0 ≤ t → 1 ≤ Φ t := fun t ht => hΦz ▸ hmono.monotone ht
  have hΦn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => zero_le_one.trans (hΦg t ht)
  have hΦR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hΦ1 t ht]; ring
  have he : ∀ q, collarTwist c Φ (c q) = c (halfLineMap Φ q.1, q.2) := collarTwist_apply hci Φ
  have heo : ∀ p ∉ range c, collarTwist c Φ p = p := fun p hp => collarTwist_of_notMem_range hp Φ
  have hcoord : ∀ t, halfLineCoord (halfLineMap Φ t) = Φ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hΦn _ (halfLineCoord_nonneg t))
  have hbd : ∀ q, c q ∈ (𝓡∂ 3).boundary M ↔ halfLineCoord q.1 = 0 := fun q => by
    constructor
    · intro h
      have h1 : q = (halfLineMk 0, ⟨c q, h⟩) := hci (hc0 ⟨c q, h⟩).symm
      rw [h1]
      simp
    · intro h
      have h1 : q = (halfLineMk 0, q.2) := Prod.ext (by rw [← h, halfLineMk_coord]) rfl
      rw [h1, hc0]
      exact q.2.2
  -- the height, measured from the pushed boundary
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb1 : ∀ t, 0 ≤ t → t ≤ 2 → b t = 1 := fun t h0 h2 => b.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0])
  have hb0 : ∀ t, 3 ≤ t → b t = 0 := fun t h => b.zero_of_le_dist (by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)])
  let β : ℝ → ℝ := fun t => (2 - t) * b t
  have hβ : ContDiff ℝ ∞ β := (contDiff_const.sub contDiff_id).mul b.contDiff
  have hβ2 : ∀ t, 0 ≤ t → t ≤ 2 → β t = 2 - t := fun t h0 h2 => by simp [β, hb1 t h0 h2]
  have hβ3 : ∀ t, 2 ≤ t → β t ≤ 0 := fun t h =>
    mul_nonpos_of_nonpos_of_nonneg (by linarith) b.nonneg
  let τ : M → ℝ := fun p => 1 - collarFun c β p
  have hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ := contMDiff_const.sub
    (contMDiff_collarFun hc hci hβ (R := 3) fun t ht => by simp [β, hb0 t ht])
  have hτc : ∀ q, τ (c q) = 1 - β (halfLineCoord q.1) := fun q => by
    simp only [τ, collarFun_apply hci]
  have hτo : ∀ p ∉ range c, τ p = 1 := fun p hp => by
    simp only [τ, collarFun_of_notMem_range hp, sub_zero]
  have hes := contMDiff_collarTwist hc hci hΦ hΦn hΦR
  refine ⟨collarTwist c Φ, τ, hes,
    injective_collarTwist hci hΦn hmono.injective.injOn, fun p => ?_, fun p => ?_, fun p => ?_, hτ,
    fun q => ?_, fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      have h1 := (((hc _).bijective_mfderiv (by simp)).1.comp
        (injective_mfderiv_prodMap_halfLineMap hΦ hΦn hd q))
      have h2 : collarTwist c Φ ∘ c = c ∘ Prod.map (halfLineMap Φ) id := funext he
      refine Injective.of_comp_right (g := mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c q) ?_
        ((hc q).bijective_mfderiv (by simp)).2
      have h3 := mfderiv_comp q (hes.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp))
      rw [h2, mfderiv_comp q (hc.contMDiff.mdifferentiableAt (by simp))
        (((contMDiff_halfLineMap hΦ hΦn).prodMap contMDiff_id).mdifferentiableAt (by simp))] at h3
      intro v w h
      exact h1 ((DFunLike.congr_fun h3 v).trans (h.trans (DFunLike.congr_fun h3 w).symm))
    · exact ((isLocalDiffeomorphAt_collarTwist_of_notMem hc.contMDiff.continuous hci hΦR
        fun ⟨q, _, h⟩ => hp ⟨q, h⟩).bijective_mfderiv (by simp)).1
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he]
      intro h
      have h1 := (hbd _).1 h
      rw [hcoord] at h1
      linarith [hΦg _ (halfLineCoord_nonneg q.1)]
    · rw [heo p hp]
      exact fun h => hp ⟨_, hc0 ⟨p, h⟩⟩
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he, hcf, hcf]
    · rw [heo p hp]
  · rw [range_collarTwist hci (hΦz ▸ zero_le_one) (fun t ht => hmono.monotone ht) fun s hs =>
      ⟨Φ.symm s, ?_, Φ.apply_symm_apply s⟩]
    · rw [hΦz]
      by_cases hq : q ∈ range c
      · obtain ⟨q, rfl⟩ := hq
        have h1 : c q ∈ c '' {q | halfLineCoord q.1 < 1} ↔ halfLineCoord q.1 < 1 :=
          hci.mem_set_image
        rw [mem_compl_iff, h1, not_lt, hτc]
        rcases le_total (halfLineCoord q.1) 2 with h | h
        · rw [hβ2 _ (halfLineCoord_nonneg _) h]
          constructor <;> intro <;> linarith
        · exact iff_of_true (by linarith) (by linarith [hβ3 _ h])
      · rw [hτo q hq]
        exact iff_of_true (fun ⟨q', _, h⟩ => hq ⟨q', h⟩) zero_le_one
    · by_contra h
      have h1 := hmono (not_le.1 h)
      rw [Φ.apply_symm_apply] at h1
      exact h1.not_ge hs
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he, hτc, hbd]
      dsimp only
      rw [hcoord]
      have h0 := halfLineCoord_nonneg q.1
      rcases h0.eq_or_lt with h | h
      · rw [← h, hΦz, hβ2 1 zero_le_one (by norm_num)]
        norm_num
      · refine iff_of_false (fun h' => ?_) h.ne'
        have h1 : 1 < Φ (halfLineCoord q.1) := hΦz ▸ hmono h
        rcases le_total (Φ (halfLineCoord q.1)) 2 with h2 | h2
        · rw [hβ2 _ (by linarith) h2] at h'
          linarith
        · linarith [hβ3 _ h2]
    · rw [heo p hp, hτo p hp]
      exact iff_of_false one_ne_zero fun h => hp ⟨_, hc0 ⟨p, h⟩⟩
  · have h1 : collarTwist c Φ p = c (halfLineMk 1, ⟨p, hp⟩) := by
      have h := he (halfLineMk 0, ⟨p, hp⟩)
      rwa [hc0, halfLineMap_mk _ le_rfl, hΦz] at h
    have hcd := hc.contMDiff.mdifferentiableAt (x := (halfLineMk 1, ⟨p, hp⟩)) (by simp)
    rw [h1]
    refine ⟨mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 1, ⟨p, hp⟩)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2))),
      ?_, fun h => ?_⟩
    · rw [mfderiv_apply_mfderiv_collar (κ := -1) (σ := 1) hcd (hτ.mdifferentiableAt (by simp)) ?_]
      · exact one_pos
      · have h2 : halfLineCoord (halfLineMk 1) < 2 := by
          rw [halfLineCoord_mk_of_nonneg zero_le_one]
          norm_num
        filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds h2] with q hq
        rw [hτc, hβ2 _ (halfLineCoord_nonneg _) (le_of_lt hq)]
        ring
    · have h2 : ∀ t, f (c (t, ⟨p, hp⟩)) = 0 := fun t => by
        rw [← sign_eq_zero_iff, hcf, h, sign_zero]
      have h3 := (hf.mdifferentiableAt (x := c (halfLineMk 1, ⟨p, hp⟩)) (by simp)).hasMFDerivAt.comp
        (halfLineMk 1) (hcd.hasMFDerivAt.comp (halfLineMk 1) ((hasMFDerivAt_id (I := 𝓡∂ 1)
          (halfLineMk 1)).prodMk (hasMFDerivAt_const (I' := 𝓡 2) (⟨p, hp⟩ : (𝓡∂ 3).boundary M)
            (halfLineMk 1))))
      exact DFunLike.congr_fun (hasMFDerivAt_unique h3 ((hasMFDerivAt_const (0 : ℝ)
        (halfLineMk 1)).congr_of_eventuallyEq (Eventually.of_forall h2)))
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))

end Manifold3
