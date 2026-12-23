/-
The part of a manifold above a depth in its collar.
-/
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Topology.CollarRetraction

/-!
# The core above a collar

The part of a collared compact space at depth at least `a` in the collar, for `0 < a < 1`, is
carried onto the whole space by retracting the collar up to depth `a` onto the bottom.  The depth
is smooth where it is less than one.

## Main results

* `Manifold.exists_homeomorph_collarCore`
* `Manifold.contMDiffOn_collarDepth`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : EuclideanHalfSpace 1 × B → X}

/-- **The core above a depth is the whole space.**  A map of a collared compact space carries its
part at depth at least `a` homeomorphically onto the space, exactly the depth `a` to the
bottom. -/
theorem exists_homeomorph_collarCore [CompactSpace X] [T2Space X] [CompactSpace B]
    (hc : IsOpenEmbedding c) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ (e : {x | a ≤ collarDepth c x} ≃ₜ X) (Q : C(X, X)), (∀ x, e x = Q x) ∧
      ∀ x : {x | a ≤ collarDepth c x},
        collarDepth c x = a ↔ e x ∈ range fun b => c (halfLineMk 0, b) := by
  have hnn : ∀ r : EuclideanHalfSpace 1, 0 ≤ a * halfLineCoord r := fun r =>
    mul_nonneg h0.le (halfLineCoord_nonneg r)
  have hnn' : ∀ r : EuclideanHalfSpace 1, 0 ≤ a⁻¹ * halfLineCoord r := fun r =>
    mul_nonneg (inv_nonneg.2 h0.le) (halfLineCoord_nonneg r)
  let σ : EuclideanHalfSpace 1 ≃ₜ EuclideanHalfSpace 1 :=
    { toFun := fun r => halfLineMk (a * halfLineCoord r)
      invFun := fun r => halfLineMk (a⁻¹ * halfLineCoord r)
      left_inv := fun r => halfLine_ext (by
        rw [halfLineCoord_mk_of_nonneg (hnn' _), halfLineCoord_mk_of_nonneg (hnn r),
          inv_mul_cancel_left₀ h0.ne'])
      right_inv := fun r => halfLine_ext (by
        rw [halfLineCoord_mk_of_nonneg (hnn _), halfLineCoord_mk_of_nonneg (hnn' r),
          mul_inv_cancel_left₀ h0.ne'])
      continuous_toFun := continuous_halfLineMk.comp (continuous_halfLineCoord.const_mul a)
      continuous_invFun := continuous_halfLineMk.comp (continuous_halfLineCoord.const_mul a⁻¹) }
  set c' : EuclideanHalfSpace 1 × B → X := fun p => c (σ p.1, p.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp (σ.prodCongr (Homeomorph.refl B)).isOpenEmbedding
  have hbot : ∀ b, c' (halfLineMk 0, b) = c (halfLineMk 0, b) := fun b => by
    show c (halfLineMk (a * halfLineCoord (halfLineMk 0)), b) = _
    rw [halfLineCoord_mk_of_nonneg le_rfl, mul_zero]
  have hcoord : ∀ r, halfLineCoord (σ r) = a * halfLineCoord r := fun r =>
    halfLineCoord_mk_of_nonneg (hnn r)
  have hset : ∀ x, a ≤ collarDepth c x ↔ collarDepth c' x = 1 := by
    intro x
    by_cases hx : x ∈ range c'
    · obtain ⟨⟨r, b⟩, rfl⟩ := hx
      rw [collarDepth_apply hc'.injective, show c' (r, b) = c (σ r, b) from rfl,
        collarDepth_apply hc.injective, hcoord, min_eq_right_iff, le_min_iff]
      exact ⟨fun h => le_of_mul_le_mul_left (by simpa using h.1) h0,
        fun h => ⟨by simpa using mul_le_mul_of_nonneg_left h h0.le, h1.le⟩⟩
    · refine iff_of_true ?_ (collarDepth_of_notMem hx)
      rw [collarDepth_of_notMem fun ⟨⟨r, b⟩, hr⟩ => hx ⟨(σ.symm r, b), by
        rw [show c' (σ.symm r, b) = c (σ (σ.symm r), b) from rfl, σ.apply_symm_apply, hr]⟩]
      exact h1.le
  obtain ⟨Q, hQ, -⟩ := exists_collarRetract_homotopy hc'
  have hcpt : CompactSpace {x | a ≤ collarDepth c x} :=
    isCompact_iff_compactSpace.1
      (isClosed_le continuous_const (continuous_collarDepth hc)).isCompact
  have hbij : Bijective fun x : {x | a ≤ collarDepth c x} => Q x := by
    simp only [hQ]
    refine ⟨fun x y h => Subtype.ext (eq_of_collarRetract_eq hc'.injective h
      (((hset _).1 x.2).trans ((hset _).1 y.2).symm)), fun y => ?_⟩
    obtain ⟨x, hx, hxd⟩ := exists_collarRetract_eq (y := y) hc'.injective
      ⟨zero_le_one, le_rfl⟩ (.inl rfl)
    exact ⟨⟨x, (hset x).2 hxd⟩, hx⟩
  refine ⟨(show Continuous (Equiv.ofBijective _ hbij) from
    Q.continuous.comp continuous_subtype_val).homeoOfEquivCompactToT2, Q, fun x => rfl,
    fun ⟨x, hx⟩ => ?_⟩
  show collarDepth c x = a ↔ Q x ∈ _
  rw [hQ]
  by_cases hxr : x ∈ range c'
  · obtain ⟨⟨r, b⟩, rfl⟩ := hxr
    rw [collarRetract_apply hc'.injective, show c' (r, b) = c (σ r, b) from rfl,
      collarDepth_apply hc.injective, hcoord]
    have hr : 1 ≤ halfLineCoord r := by
      have := (hset _).1 hx
      rwa [collarDepth_apply hc'.injective, min_eq_right_iff] at this
    constructor
    · intro h
      rcases min_choice (a * halfLineCoord r) 1 with h' | h'
      · have h2 : halfLineCoord r = 1 :=
          mul_left_cancel₀ h0.ne' ((h'.symm.trans h).trans (mul_one a).symm)
        exact ⟨b, by rw [collarSlide_of_le_one h2.le, hbot]⟩
      · exact absurd (h'.symm.trans h) h1.ne'
    · rintro ⟨b', hb'⟩
      have h2 : collarSlide (halfLineCoord r) = 0 := by
        have h3 := congrArg (halfLineCoord ∘ Prod.fst) (hc'.injective ((hbot b').trans hb'))
        simpa [halfLineCoord_mk_of_nonneg (collarSlide_nonneg _),
          halfLineCoord_mk_of_nonneg le_rfl] using h3.symm
      have h4 : collarSlide 1 = 0 := collarSlide_of_le_one le_rfl
      rw [collarSlide_injOn hr (le_refl (1 : ℝ)) (h2.trans h4.symm), mul_one, min_eq_left h1.le]
  · rw [collarRetract_of_notMem hxr]
    refine iff_of_false (fun h => ?_) fun ⟨b, hb⟩ => hxr ⟨_, (hbot b).trans hb⟩
    rw [collarDepth_of_notMem fun ⟨⟨r, b⟩, hr⟩ => hxr ⟨(σ.symm r, b), by
      rw [show c' (σ.symm r, b) = c (σ (σ.symm r), b) from rfl, σ.apply_symm_apply, hr]⟩] at h
    exact h1.ne' h

variable {m : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) B]

/-- The depth in a smooth collar is smooth where it is less than one. -/
theorem contMDiffOn_collarDepth (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) J ∞ c)
    (hinj : Injective c) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (collarDepth c) {x | collarDepth c x < 1} := by
  intro x hx
  obtain ⟨p, rfl⟩ : x ∈ range c := by
    by_contra h
    exact lt_irrefl (1 : ℝ) ((collarDepth_of_notMem h) ▸ hx)
  have hp : halfLineCoord p.1 < 1 := by
    rw [mem_ofPred_eq, collarDepth_apply hinj, min_lt_iff] at hx
    exact hx.resolve_right (lt_irrefl _)
  have hinv : (hc p).localInverse (c p) = p := (hc p).localInverse_left_inv
    (hc p).localInverse_mem_target
  have hsm : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun z => halfLineCoord ((hc p).localInverse z).1) (c p) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt.comp _
      (hc p).localInverse_contMDiffAt
  refine (hsm.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hlt : ∀ᶠ z in 𝓝 (c p), halfLineCoord ((hc p).localInverse z).1 < 1 :=
    hsm.continuousAt.eventually
      (gt_mem_nhds ((congrArg (fun q => halfLineCoord q.1) hinv).trans_lt hp))
  filter_upwards [(hc p).localInverse_eventuallyEq_right, hlt] with z hz hz1
  conv_lhs => rw [← show c ((hc p).localInverse z) = z from hz]
  rw [collarDepth_apply hinj, min_eq_left hz1.le]

end Manifold
