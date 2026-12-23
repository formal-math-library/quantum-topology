/-
Hinges: collars of pieces that sit on core curves.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.TopologicalFour.Tower.CoreGrope
import Canon.Lemmas.TopologicalFour.Tower.ParallelCopy
import Canon.Lemmas.TopologicalFour.Tower.PlumbingLocalInjective
import Canon.Lemmas.TopologicalFour.Tower.Thickening.Model

/-!
# Hinges

A piece `C` attached to the core curve `k` of a piece `P` leaves the curve linearly.  If the core
of `P` is injective in the interior, then `C` has a collar, an embedded half-open annulus around
its boundary, over which a small tube of `C` is given by the formula of the attachment in the
tube of `P`.

## Main definitions and results

* `TopologicalFour.Thickening.Hinge C P k`: such a collar with the annulus of the curve.
* `TopologicalFour.Thickening.exists_hinge`: attached pieces have hinges.
-/

open scoped Manifold ContDiff
open Set Metric Topology Manifold Filter Function

noncomputable section

namespace TopologicalFour.Thickening

/-- The half-open cylinder on which collars are defined. -/
abbrev Cylinder : Type := EuclideanHalfSpace 1 × Circle

/-- The height of a point of the cylinder. -/
abbrev height (p : Cylinder) : ℝ := halfLineCoord p.1

theorem continuous_height : Continuous height :=
  continuous_halfLineCoord.comp continuous_fst

theorem height_nonneg (p : Cylinder) : 0 ≤ height p := halfLineCoord_nonneg p.1

/-- The part of the cylinder up to height `x` is compact. -/
theorem isCompact_height_le (x : ℝ) : IsCompact {p : Cylinder | height p ≤ x} := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := x)).image continuous_halfLineMk).prod
    isCompact_univ |>.of_isClosed_subset (isClosed_le continuous_height continuous_const) ?_
  rintro ⟨q, θ⟩ hp
  exact ⟨⟨halfLineCoord q, ⟨halfLineCoord_nonneg q, hp⟩, halfLineMk_coord q⟩, mem_univ θ⟩

/-- The coordinate of the half line is regular. -/
theorem injective_mfderiv_halfLineCoord (q : EuclideanHalfSpace 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord q) := by
  let L : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 fun _ => t
  have hL : ContDiff ℝ 1 L := by fun_prop
  have hcomp : L ∘ halfLineCoord = (𝓡∂ 1 : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)) := by
    funext x
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  have h := mfderiv_comp q (hL.contMDiff.mdifferentiableAt one_ne_zero)
    ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero (x := q))
  rw [hcomp, (ModelWithCorners.hasMFDerivAt (𝓡∂ 1)).mfderiv] at h
  intro u v huv
  exact (DFunLike.congr_fun h u).trans ((congrArg _ huv).trans (DFunLike.congr_fun h v).symm)

theorem mem_boundary_cylinder_iff (p : Cylinder) :
    ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint p ↔ height p = 0 := by
  change p ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary Cylinder ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => (mem_boundary_euclideanHalfSpace_iff _).1 h.1,
    fun h => ⟨(mem_boundary_euclideanHalfSpace_iff _).2 h, mem_univ _⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A **hinge** of the piece `C` on the curve `k` of `P`: an annulus around the curve, a collar of
`C` and a width up to which the collar is an embedding and the tube of `C` of that radius is given
by the linear formula of the attachment. -/
structure Hinge (C P : FramedPiece M) (k : Fin P.genus × Bool) where
  /-- The annulus around the curve. -/
  annulus : Circle × ℝ → P.carrier
  /-- The collar. -/
  collar : Cylinder → C.carrier
  /-- The width. -/
  width : ℝ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The annulus is smooth. -/
  contMDiff_annulus : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ annulus
  /-- The annulus is embedded. -/
  injective_annulus : Injective annulus
  /-- The annulus is regular. -/
  injective_mfderiv_annulus : ∀ p,
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) annulus p)
  /-- The annulus lies in the interior. -/
  annulus_mem_interior : ∀ p, annulus p ∈ (𝓡∂ 2).interior P.carrier
  /-- The middle of the annulus is the curve. -/
  annulus_zero : ∀ θ, annulus (θ, 0) = P.curve k θ
  /-- The collar is smooth. -/
  contMDiff_collar : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ collar
  /-- The bottom of the collar is the boundary circle. -/
  collar_zero : ∀ θ, collar (halfLineMk 0, θ) = C.bound θ
  /-- The collar is an embedding up to the width. -/
  injOn_collar : InjOn collar {p | height p ≤ width}
  /-- The collar has local inverses. -/
  isLocalDiffeomorphAt_collar : ∀ p, height p < width →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ collar p
  /-- Over the collar the tube is the linear one. -/
  tube_eq : ∀ p, height p ≤ width → ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) width,
    C.tube (collar p, w) = P.tube (annulus (p.2, w 0), P.side k • !₂[height p, w 1])

theorem side_ne_zero (P : FramedPiece M) (k : Fin P.genus × Bool) : P.side k ≠ 0 := by
  unfold FramedPiece.side
  split_ifs <;> norm_num

/-- The points near the curve in the tube of `P` as a function of angle and height. -/
def seam (P : FramedPiece M) (k : Fin P.genus × Bool) (c : Circle × ℝ → P.carrier)
    (q : ℝ × Circle) : P.carrier × EuclideanSpace ℝ (Fin 2) :=
  (c (q.2, 0), P.side k • !₂[q.1, 0])

theorem injective_mfderiv_seam (P : FramedPiece M) (k : Fin P.genus × Bool)
    {c : Circle × ℝ → P.carrier} (hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ c)
    (hci : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) c p)) (q : ℝ × Circle) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 2)) (seam P k c) q) := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => P.side k • !₂[x, 0]
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.const_smul _ (contDiff_piLp' 2 fun i => ?_)
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hψ : ContDiff ℝ 1 fun w : EuclideanSpace ℝ (Fin 2) => (P.side k)⁻¹ * w 0 := by fun_prop
  have hgi : ∀ x, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g x) := fun x =>
    injective_mfderiv_comp_of_leftInverse (f := id) (φ := g)
      (ψ := fun w => (P.side k)⁻¹ * w 0) mdifferentiableAt_id
      (by rw [mfderiv_id]; exact injective_id) (hg.contMDiff.mdifferentiableAt (by simp))
      (hψ.contMDiff.mdifferentiableAt one_ne_zero) fun y => by
        simp [g, inv_mul_cancel_left₀ (side_ne_zero P k)]
  let c₀ : Circle → P.carrier := fun θ => c (θ, 0)
  have hc₀ : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ c₀ := hc.comp (contMDiff_id.prodMk contMDiff_const)
  have hc₀i : Injective (mfderiv (𝓡 1) (𝓡∂ 2) c₀ q.2) :=
    injective_mfderiv_comp_of_leftInverse (φ := fun θ : Circle => (θ, (0 : ℝ))) (ψ := Prod.fst)
      ((hc _).mdifferentiableAt (by simp)) (hci _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) mdifferentiableAt_fst fun _ => rfl
  have hseam : seam P k c = Prod.swap ∘ Prod.map g c₀ := rfl
  have hswap : Injective (mfderiv ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2))
      (Prod.swap : EuclideanSpace ℝ (Fin 2) × P.carrier → _) (Prod.map g c₀ q)) :=
    injective_mfderiv_comp_of_leftInverse (f := id) (φ := Prod.swap) (ψ := Prod.swap)
      mdifferentiableAt_id (by rw [mfderiv_id]; exact injective_id)
      (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
      (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst) Prod.swap_swap
  rw [hseam, mfderiv_comp q (g := Prod.swap)
    (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
    ((hg.contMDiff.mdifferentiableAt (by simp)).prodMap ((hc₀ _).mdifferentiableAt (by simp))),
    mfderiv_prodMap (hg.contMDiff.mdifferentiableAt (by simp))
      ((hc₀ _).mdifferentiableAt (by simp))]
  exact hswap.comp ((hgi q.1).prodMap hc₀i)

/-- **Attached pieces have hinges** when the core of the piece below is injective in the
interior. -/
theorem exists_hinge [T2Space M] {C P : FramedPiece M} {k : Fin P.genus × Bool}
    (h : C.IsAttachedAtCore P k) (hP : InjOn P.core ((𝓡∂ 2).interior P.carrier)) :
    Nonempty (Hinge C P k) := by
  obtain ⟨c, hc0, hc, hcinj, hci, hcint, e, ε, hε, he, he0, heq⟩ := h
  -- the collar, defined on the whole cylinder
  let clamp : ℝ → ℝ := fun x => ε / 2 * squash (2 / ε * x)
  have hclamp : ContDiff ℝ ∞ clamp :=
    contDiff_const.mul (contDiff_squash.comp (contDiff_const.mul contDiff_id))
  have hsq0 : squash 0 = 0 := squash_eq_self (by simp)
  have hclamp_mem : ∀ p : Cylinder, clamp (height p) ∈ Ico 0 ε := fun p => by
    constructor
    · refine mul_nonneg (by positivity) ?_
      rw [← hsq0]
      exact strictMono_squash.monotone (mul_nonneg (by positivity) (height_nonneg p))
    · have := (abs_lt.1 (abs_squash_lt (2 / ε * height p))).2
      simp only [clamp]
      nlinarith
  have hclamp_id : ∀ x, 0 ≤ x → x ≤ ε / 2 → clamp x = x := fun x h0 hx => by
    have : 2 / ε * x ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hε]; linarith
    simp only [clamp, squash_eq_self (abs_le.2 ⟨by nlinarith [div_pos two_pos hε], this⟩)]
    field_simp
  let col : Cylinder → C.carrier := fun p => e (p.2, clamp (height p))
  have hcol : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ col :=
    he.comp_contMDiff (contMDiff_snd.prodMk
      (hclamp.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)))
      fun p => ⟨mem_univ _, hclamp_mem p⟩
  have hcoleq : ∀ p, height p ≤ ε / 2 → ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε,
      C.tube (col p, w) = P.tube (c (p.2, w 0), P.side k • !₂[height p, w 1]) := fun p hp w hw => by
    simp only [col, hclamp_id _ (height_nonneg p) hp]
    exact heq p.2 _ ⟨height_nonneg p, by linarith⟩ w hw
  -- the tube of `P` is injective near the curve
  let K : Set (P.carrier × EuclideanSpace ℝ (Fin 2)) := (fun θ => (c (θ, 0), 0)) '' univ
  have hK : IsCompact K := isCompact_univ.image
    ((hc.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
  have hKinj : InjOn P.tube K := by
    rintro _ ⟨θ, -, rfl⟩ _ ⟨θ', -, rfl⟩ hθ
    exact Prod.ext (hP (hcint (θ, 0)) (hcint (θ', 0)) hθ) rfl
  obtain ⟨T, hTo, hKT, hTinj⟩ := hKinj.exists_isOpen_superset hK
    (fun x _ => P.contMDiff_tube.continuous.continuousAt) fun x _ =>
      exists_nhds_injOn_of_injective_mfderiv (P.contMDiff_tube.contMDiffAt.of_le (by simp))
        (P.injective_mfderiv_tube x)
  -- a height up to which the seam lies there
  have hseam : Continuous fun q : ℝ × Circle => seam P k c q := by
    refine (hc.continuous.comp (continuous_snd.prodMk continuous_const)).prodMk ?_
    fun_prop
  obtain ⟨η, hη, hηT⟩ : ∃ η > 0, ∀ x, |x| < η → ∀ θ ∈ (univ : Set Circle),
      seam P k c (x, θ) ∈ T := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ θ ∈ (univ : Set Circle), seam P k c (x, θ) ∈ T :=
      isCompact_univ.eventually_forall_of_forall_eventually fun θ _ =>
        hseam.continuousAt.eventually_mem (hTo.mem_nhds (hKT ⟨θ, mem_univ θ, Prod.ext rfl (by
          ext i; fin_cases i <;> simp [seam])⟩))
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨η, hη, fun x hx => hη' (by simpa using hx)⟩
  set δ := min (η / 2) (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hη) (half_pos hε)
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hcore : ∀ p, height p ≤ ε / 2 → C.core (col p) = P.tube (seam P k c (height p, p.2)) :=
    fun p hp => by
      have := hcoleq p hp 0 (mem_closedBall_self hε.le)
      simpa [FramedPiece.core, seam] using this
  have hmem : ∀ p, height p ≤ δ → seam P k c (height p, p.2) ∈ T := fun p hp =>
    hηT _ (by rw [abs_of_nonneg (height_nonneg p)]; linarith [hp.trans (min_le_left _ _)])
      _ (mem_univ _)
  have hinj : InjOn col {p | height p ≤ δ} := by
    intro p hp p' hp' hpp
    have h := congrArg C.core hpp
    rw [hcore p (hp.trans hδε), hcore p' (hp'.trans hδε)] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hTinj (hmem p hp) (hmem p' hp') h)
    have hθ : p.2 = p'.2 := congrArg Prod.fst (hcinj h₁)
    have hx : height p = height p' := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
        (smul_right_injective _ (side_ne_zero P k) h₂)
    exact Prod.ext (halfLine_ext hx) hθ
  have hbij : ∀ p, height p < δ →
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) col p) := by
    intro p hp
    have hev : (fun q => C.tube (col q, 0)) =ᶠ[𝓝 p]
        (P.tube ∘ seam P k c ∘ Prod.map halfLineCoord id) := by
      filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds hp] with q hq
      exact hcore q (hq.le.trans hδε)
    have hmap : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
        (Prod.map halfLineCoord (id : Circle → Circle)) p :=
      (contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero).prodMap mdifferentiableAt_id
    have hsd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 2)) (seam P k c)
        (Prod.map halfLineCoord id p) := by
      refine ((hc _).mdifferentiableAt (by simp) |>.comp _
        (mdifferentiableAt_snd.prodMk mdifferentiableAt_const)).prodMk ?_
      have hg : ContDiff ℝ ∞ fun x : ℝ => P.side k • !₂[x, (0 : ℝ)] := by
        refine ContDiff.const_smul _ (contDiff_piLp' 2 fun i => ?_)
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
      exact (hg.contMDiff.mdifferentiableAt (by simp)).comp _ mdifferentiableAt_fst
    have hR : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 4)
        (P.tube ∘ seam P k c ∘ Prod.map halfLineCoord id) p) := by
      rw [mfderiv_comp p ((P.contMDiff_tube _).mdifferentiableAt (by simp)) (hsd.comp p hmap),
        mfderiv_comp p hsd hmap, mfderiv_prodMap
          (contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero) mdifferentiableAt_id]
      refine (P.injective_mfderiv_tube _).comp ((injective_mfderiv_seam P k hc hci _).comp ?_)
      exact (injective_mfderiv_halfLineCoord _).prodMap (by rw [mfderiv_id]; exact injective_id)
    have hi : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 2))
        (fun s : C.carrier => (s, (0 : EuclideanSpace ℝ (Fin 2)))) (col p) :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    rw [← hev.mfderiv_eq, show (fun q => C.tube (col q, 0)) =
      C.tube ∘ (fun s : C.carrier => (s, (0 : EuclideanSpace ℝ (Fin 2)))) ∘ col from rfl,
      mfderiv_comp p ((C.contMDiff_tube _).mdifferentiableAt (by simp))
        (hi.comp p ((hcol p).mdifferentiableAt (by simp))),
      mfderiv_comp p hi ((hcol p).mdifferentiableAt (by simp))] at hR
    have hinjd : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) col p) := fun u v huv =>
      hR (congrArg (mfderiv _ _ C.tube _) (congrArg (mfderiv _ _
        (fun s : C.carrier => (s, (0 : EuclideanSpace ℝ (Fin 2)))) _) huv))
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) col p).toLinearMap
    exact ⟨hinjd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (by simp)).1 hinjd⟩
  refine ⟨⟨c, col, δ, hδ, hc, hcinj, hci, hcint, hc0, hcol, fun θ => ?_, hinj, fun p hp => ?_,
    fun p hp w hw => hcoleq p (hp.trans hδε) w
      (closedBall_subset_closedBall (by linarith) hw)⟩⟩
  · simp [col, height, hclamp_id 0 le_rfl (half_pos hε).le, he0]
  · rcases (height_nonneg p).eq_or_lt with h0 | h0
    · obtain ⟨q, θ⟩ := p
      obtain rfl : q = halfLineMk 0 := halfLine_ext (by simpa [height] using h0.symm)
      refine isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv hcol θ (hbij _ hp)
        (.of_forall fun θ' => ?_)
      rw [← C.range_bound]
      exact ⟨θ', by simp [col, height, hclamp_id 0 le_rfl (half_pos hε).le, he0]⟩
    · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ (.of_forall fun q => hcol q)
        (hbij p hp)
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, mem_boundary_cylinder_iff]
      exact h0.ne'

end TopologicalFour.Thickening
