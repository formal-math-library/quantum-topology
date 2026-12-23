/-
The bend of a hinge: the change of coordinates that straightens an attachment.
-/
import Canon.Lemmas.TopologicalFour.Tower.Thickening.Hinge

/-!
# Bending at a hinge

For a hinge of a piece `C` on a curve of `P` and a small radius `r` the bend is a map of the
surface of `C` times the plane into itself: outside a thin collar the fibre is scaled by `r`, and
in the collar the rescaled bend acts on height and angle.  The tube of `C` composed with the bend
leaves the tube of radius `r` of `P` straight outwards.

## Main definitions and results

* `TopologicalFour.Thickening.Hinge.bendMap`: the bend.
* `TopologicalFour.Thickening.Hinge.contMDiff_bendMap`,
  `TopologicalFour.Thickening.Hinge.injective_mfderiv_bendMap`,
  `TopologicalFour.Thickening.Hinge.injective_bendMap`: it is a smooth injective immersion.
-/

open scoped Manifold ContDiff
open Set Metric Topology Manifold Filter Function

noncomputable section

namespace TopologicalFour.Thickening

/-- A map with a smooth left inverse near a point is regular there. -/
theorem injective_mfderiv_of_eventually_leftInverse {EA HA EB HB : Type*} [NormedAddCommGroup EA]
    [NormedSpace ℝ EA] [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*}
    [TopologicalSpace A] [ChartedSpace HA A] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
    [ChartedSpace HB B] {φ : A → B} {ψ : B → A} {p : A} (hφ : MDifferentiableAt IA IB φ p)
    (hψ : MDifferentiableAt IB IA ψ (φ p)) (h : ∀ᶠ x in 𝓝 p, ψ (φ x) = x) :
    Injective (mfderiv IA IB φ p) := by
  have hc := mfderiv_comp p hψ hφ
  rw [(show ψ ∘ φ =ᶠ[𝓝 p] id from h).mfderiv_eq, mfderiv_id] at hc
  exact LeftInverse.injective (g := mfderiv IB IA ψ (φ p))
    fun v => (DFunLike.congr_fun hc v).symm

/-- The rescaled bend of height and angle. -/
def bendScaled (r : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := r • bend (r⁻¹ * v.1, v.2)

theorem contDiff_bendScaled (r : ℝ) : ContDiff ℝ ∞ (bendScaled r) :=
  ((contDiff_bend.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))).const_smul r

theorem injective_fderiv_bendScaled {r : ℝ} (hr : 0 < r) {v : ℝ × ℝ} (hv : 0 ≤ v.1) :
    Injective (fderiv ℝ (bendScaled r) v) := by
  have hL : HasFDerivAt (fun v : ℝ × ℝ => (r⁻¹ * v.1, v.2))
      ((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) v :=
    (hasFDerivAt_fst.const_mul r⁻¹).prodMk hasFDerivAt_snd
  have h := ((contDiff_bend.differentiable (by simp) _).hasFDerivAt.comp v hL).const_smul r
  rw [show fderiv ℝ (bendScaled r) v = _ from h.fderiv]
  intro a b hab
  have h' := injective_fderiv_bend (p := (r⁻¹ * v.1, v.2))
    (mul_nonneg (inv_nonneg.2 hr.le) hv) (smul_right_injective _ hr.ne' hab)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
  exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hr.ne') h₁) h₂

/-- The bend in the coordinates of the cylinder times the plane. -/
def bendAt (r : ℝ) (x : Cylinder × EuclideanSpace ℝ (Fin 2)) :
    Cylinder × EuclideanSpace ℝ (Fin 2) :=
  ((halfLineMk (bendScaled r (height x.1, x.2 1)).1, x.1.2),
    !₂[r * x.2 0, (bendScaled r (height x.1, x.2 1)).2])

/-- The bend raises points off the bottom of the cylinder. -/
theorem bendScaled_fst_pos {r : ℝ} (hr : 0 < r) {v : ℝ × ℝ} (hv : 0 ≤ v.1) :
    0 < (bendScaled r v).1 :=
  mul_pos hr (bendFst_pos (p := (r⁻¹ * v.1, v.2)) (mul_nonneg (inv_nonneg.2 hr.le) hv))

theorem height_bendAt {r : ℝ} (hr : 0 < r) (x : Cylinder × EuclideanSpace ℝ (Fin 2)) :
    height (bendAt r x).1 = (bendScaled r (height x.1, x.2 1)).1 :=
  halfLineCoord_mk_of_nonneg (bendScaled_fst_pos hr (v := (height x.1, x.2 1))
    (height_nonneg x.1)).le

/-- Far from the bottom the bend scales the fibre. -/
theorem bendAt_eq_smul {r : ℝ} (hr : 0 < r) {x : Cylinder × EuclideanSpace ℝ (Fin 2)}
    (h : r * bendLength ≤ height x.1) : bendAt r x = (x.1, r • x.2) := by
  have hb : bendScaled r (height x.1, x.2 1) = (height x.1, r * x.2 1) := by
    have hτ : bendLength ≤ r⁻¹ * height x.1 := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
      exact h
    rw [bendScaled, bend_eq_self _ hτ, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  rw [bendAt, hb]
  refine Prod.ext (Prod.ext (halfLineMk_coord _) rfl) ?_
  ext i
  fin_cases i <;> simp

theorem contMDiff_bendAt {r : ℝ} (hr : 0 < r) :
    ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) ∞
      (bendAt r) := by
  have h₁ : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun x : Cylinder × EuclideanSpace ℝ (Fin 2) =>
        bendScaled r (height x.1, x.2 1) := by
    refine (contDiff_bendScaled r).contMDiff.comp (.prodMk_space ?_ ?_)
    · exact contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_fst)
    · exact (show ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 by fun_prop).contMDiff.comp
        contMDiff_snd
  refine ((contMDiff_halfLineMk_comp ((contDiff_fst (n := ∞)).contMDiff.comp h₁)
    fun x => (bendScaled_fst_pos hr (v := (height x.1, x.2 1)) (height_nonneg x.1)).le).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk ?_
  · have h₂ : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ => (!₂[r * v.2, v.1.2] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact contDiff_const.mul contDiff_snd
        · exact contDiff_snd.comp contDiff_fst
    exact h₂.contMDiff.comp (h₁.prodMk_space
      ((show ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 by fun_prop).contMDiff.comp
        contMDiff_snd))

/-- Angle, height and fibre coordinates of a point of the cylinder times the plane. -/
def coords (x : Cylinder × EuclideanSpace ℝ (Fin 2)) : Circle × ((ℝ × ℝ) × ℝ) :=
  (x.1.2, ((height x.1, x.2 1), x.2 0))

theorem coords_injective : Injective coords := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
  obtain ⟨h₅, h₆⟩ := Prod.mk.inj h₃
  refine Prod.ext (Prod.ext (halfLine_ext h₅) h₁) ?_
  ext i
  fin_cases i
  exacts [h₄, h₆]

theorem injective_mfderiv_coords (x : Cylinder × EuclideanSpace ℝ (Fin 2)) :
    Injective (mfderiv (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 1).prod 𝓘(ℝ, (ℝ × ℝ) × ℝ))
      coords x) := by
  let R : (ℝ × Circle) × EuclideanSpace ℝ (Fin 2) → Circle × ((ℝ × ℝ) × ℝ) :=
    fun y => (y.1.2, ((y.1.1, y.2 1), y.2 0))
  let S : Circle × ((ℝ × ℝ) × ℝ) → (ℝ × Circle) × EuclideanSpace ℝ (Fin 2) :=
    fun z => ((z.2.1.1, z.1), !₂[z.2.2, z.2.1.2])
  have hev : ∀ i : Fin 2, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 1 fun w : EuclideanSpace ℝ (Fin 2) => w i :=
    fun i => (show ContDiff ℝ 1 fun w : EuclideanSpace ℝ (Fin 2) => w i by fun_prop).contMDiff
  have hR : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 1).prod 𝓘(ℝ, (ℝ × ℝ) × ℝ)) 1 R :=
    (contMDiff_snd.comp contMDiff_fst).prodMk
      (((contMDiff_fst.comp contMDiff_fst).prodMk_space ((hev 1).comp contMDiff_snd)).prodMk_space
        ((hev 0).comp contMDiff_snd))
  have hS : ContMDiff ((𝓡 1).prod 𝓘(ℝ, (ℝ × ℝ) × ℝ)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 2)) 1 S := by
    have h₁ : ContDiff ℝ 1 fun v : (ℝ × ℝ) × ℝ => v.1.1 := contDiff_fst.comp contDiff_fst
    have h₂ : ContDiff ℝ 1 fun v : (ℝ × ℝ) × ℝ =>
        (!₂[v.2, v.1.2] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact contDiff_snd
        · exact contDiff_snd.comp contDiff_fst
    exact ((h₁.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst).prodMk
      (h₂.contMDiff.comp contMDiff_snd)
  have hC : MDifferentiableAt (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2))
      ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 2))
      (Prod.map (Prod.map halfLineCoord (id : Circle → Circle))
        (id : EuclideanSpace ℝ (Fin 2) → _)) x :=
    ((contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero).prodMap
      mdifferentiableAt_id).prodMap mdifferentiableAt_id
  rw [show coords = R ∘ Prod.map (Prod.map halfLineCoord id) id from rfl,
    mfderiv_comp x ((hR _).mdifferentiableAt one_ne_zero) hC,
    mfderiv_prodMap ((contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero).prodMap
      mdifferentiableAt_id) mdifferentiableAt_id,
    mfderiv_prodMap (contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero) mdifferentiableAt_id]
  refine (injective_mfderiv_of_eventually_leftInverse ((hR _).mdifferentiableAt one_ne_zero)
    ((hS _).mdifferentiableAt one_ne_zero) (ψ := S) (.of_forall fun y => ?_)).comp
      (((injective_mfderiv_halfLineCoord _).prodMap ?_).prodMap ?_)
  · refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  all_goals rw [mfderiv_id]; exact injective_id

theorem injective_bendAt {r : ℝ} (hr : 0 < r) : Injective (bendAt r) := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₁
  have h₀ : r * x.2 0 = r * y.2 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h₂
  have hb₁ : (bendScaled r (height x.1, x.2 1)).2 = (bendScaled r (height y.1, y.2 1)).2 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h₂
  have hb₀ : (bendScaled r (height x.1, x.2 1)).1 = (bendScaled r (height y.1, y.2 1)).1 := by
    have := congrArg halfLineCoord h₃
    rwa [halfLineCoord_mk_of_nonneg (bendScaled_fst_pos hr (v := (height x.1, x.2 1))
        (height_nonneg _)).le, halfLineCoord_mk_of_nonneg (bendScaled_fst_pos hr
          (v := (height y.1, y.2 1)) (height_nonneg _)).le] at this
  have hb := injOn_bend (show 0 ≤ r⁻¹ * height x.1 from mul_nonneg (inv_nonneg.2 hr.le)
      (height_nonneg _)) (show 0 ≤ r⁻¹ * height y.1 from mul_nonneg (inv_nonneg.2 hr.le)
      (height_nonneg _)) (smul_right_injective _ hr.ne' (Prod.ext hb₀ hb₁))
  obtain ⟨hb₂, hb₃⟩ := Prod.mk.inj hb
  exact coords_injective (Prod.ext h₄ (Prod.ext
    (Prod.ext (mul_left_cancel₀ (inv_ne_zero hr.ne') hb₂) hb₃) (mul_left_cancel₀ hr.ne' h₀)))

theorem injective_mfderiv_bendAt {r : ℝ} (hr : 0 < r)
    (x : Cylinder × EuclideanSpace ℝ (Fin 2)) :
    Injective (mfderiv (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2))
      (bendAt r) x) := by
  let F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := Prod.map (bendScaled r) (fun t => r * t)
  have hFd : HasFDerivAt F ((fderiv ℝ (bendScaled r) (height x.1, x.2 1)).prodMap
      (r • ContinuousLinearMap.id ℝ ℝ)) ((height x.1, x.2 1), x.2 0) :=
    HasFDerivAt.prodMap ((height x.1, x.2 1), x.2 0)
      ((contDiff_bendScaled r).differentiable (by simp) _).hasFDerivAt
      ((hasFDerivAt_id _).const_mul r)
  have hFi : Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) F
      ((height x.1, x.2 1), x.2 0)) := by
    rw [mfderiv_eq_fderiv, hFd.fderiv]
    exact (injective_fderiv_bendScaled hr (height_nonneg x.1)).prodMap
      (smul_right_injective ℝ hr.ne')
  have hc : ∀ y : Cylinder × EuclideanSpace ℝ (Fin 2), MDifferentiableAt
      (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 1).prod 𝓘(ℝ, (ℝ × ℝ) × ℝ)) coords y := fun y => by
    have hev : ∀ i : Fin 2, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
        (fun w : EuclideanSpace ℝ (Fin 2) => w i) y.2 := fun i =>
      (show ContDiff ℝ 1 fun w : EuclideanSpace ℝ (Fin 2) => w i by
        fun_prop).contMDiff.mdifferentiableAt one_ne_zero
    exact (mdifferentiableAt_snd.comp y mdifferentiableAt_fst).prodMk
      (((contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero).comp y
        (mdifferentiableAt_fst.comp y mdifferentiableAt_fst) |>.prodMk_space
          ((hev 1).comp y mdifferentiableAt_snd)).prodMk_space
            ((hev 0).comp y mdifferentiableAt_snd))
  have hcomp : coords ∘ bendAt r = Prod.map id F ∘ coords := by
    funext y
    refine Prod.ext rfl (Prod.ext (Prod.ext (height_bendAt hr y) ?_) ?_) <;>
      simp [coords, bendAt, F]
  have hd := mfderiv_comp x (hc _) ((contMDiff_bendAt hr x).mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_comp x (g := Prod.map id F) (f := coords) (mdifferentiableAt_id.prodMap
      hFd.differentiableAt.mdifferentiableAt) (hc x),
    mfderiv_prodMap mdifferentiableAt_id hFd.differentiableAt.mdifferentiableAt] at hd
  have hinj := ((show Injective (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) x.1.2) by
    rw [mfderiv_id]; exact injective_id).prodMap hFi).comp (injective_mfderiv_coords x)
  intro u v huv
  refine hinj ?_
  exact ((DFunLike.congr_fun hd u).trans
    (congrArg (mfderiv _ _ coords (bendAt r x)) huv)).trans (DFunLike.congr_fun hd v).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {C P : FramedPiece M} {k : Fin P.genus × Bool}

namespace Hinge

variable (H : Hinge C P k)

/-- The open collar. -/
def region : Set C.carrier := H.collar '' {p | height p < H.width}

/-- The inverse of the collar. -/
def coord : C.carrier → Cylinder := invFunOn H.collar {p | height p ≤ H.width}

theorem coord_collar {p : Cylinder} (hp : height p ≤ H.width) : H.coord (H.collar p) = p :=
  H.injOn_collar.leftInvOn_invFunOn hp

theorem collar_coord {s : C.carrier} (hs : s ∈ H.region) : H.collar (H.coord s) = s := by
  obtain ⟨p, hp, rfl⟩ := hs
  rw [H.coord_collar (le_of_lt hp)]

theorem height_coord_lt {s : C.carrier} (hs : s ∈ H.region) : height (H.coord s) < H.width := by
  obtain ⟨p, hp, rfl⟩ := hs
  rwa [H.coord_collar (le_of_lt hp)]

theorem eventually_coord_collar {p : Cylinder} (hp : height p < H.width) :
    ∀ᶠ q in 𝓝 p, H.coord (H.collar q) = q := by
  filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds hp] with q hq
  exact H.coord_collar (le_of_lt hq)

theorem isOpen_region : IsOpen H.region := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := H.isLocalDiffeomorphAt_collar p hp
  set V := Φ.source ∩ {q | height q < H.width}
  have hV : IsOpen V := Φ.open_source.inter (isOpen_lt continuous_height continuous_const)
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV
    inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (hΦ hpΦ).symm⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq.2, hΦ hq.1⟩

theorem contMDiffAt_coord {s : C.carrier} (hs : s ∈ H.region) :
    ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ H.coord s := by
  obtain ⟨p, hp, rfl⟩ := hs
  have hl := H.isLocalDiffeomorphAt_collar p hp
  have hopen : hl.localInverse.source ∈ 𝓝 (H.collar p) :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  have hcont : ContinuousAt hl.localInverse (H.collar p) :=
    (hl.contmdiffOn_localInverse.continuousOn).continuousAt hopen
  have hsmall : ∀ᶠ y in 𝓝 (H.collar p), height (hl.localInverse y) < H.width := by
    refine hcont.eventually_mem ((isOpen_lt continuous_height continuous_const).mem_nhds ?_)
    rwa [mem_ofPred_eq, hl.localInverse_left_inv hl.localInverse_mem_target]
  refine (hl.contmdiffOn_localInverse.contMDiffAt hopen).congr_of_eventuallyEq ?_
  filter_upwards [hopen, hsmall] with y hy hy'
  conv_lhs => rw [← hl.localInverse_right_inv hy]
  exact H.coord_collar (le_of_lt hy')

/-- The boundary lies in the collar. -/
theorem boundary_subset_region : (𝓡∂ 2).boundary C.carrier ⊆ H.region := fun s hs => by
  rw [← C.range_bound] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact ⟨(halfLineMk 0, θ), by simpa [height] using H.width_pos, H.collar_zero θ⟩

/-- Collar points of positive height are interior. -/
theorem collar_mem_interior {p : Cylinder} (hp : height p < H.width) (h0 : 0 < height p) :
    H.collar p ∈ (𝓡∂ 2).interior C.carrier := by
  refine ((H.isLocalDiffeomorphAt_collar p hp).isInteriorPoint_iff (by simp)).1 ?_
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, mem_boundary_cylinder_iff]
  exact h0.ne'

open scoped Classical in
/-- **The bend** at the hinge `H` of radius `r`. -/
def bendMap (r : ℝ) (x : C.carrier × EuclideanSpace ℝ (Fin 2)) :
    C.carrier × EuclideanSpace ℝ (Fin 2) :=
  if x.1 ∈ H.region then
    (H.collar (bendAt r (H.coord x.1, x.2)).1, (bendAt r (H.coord x.1, x.2)).2)
  else (x.1, r • x.2)

/-- The radius is small for the hinge. -/
def Small (r : ℝ) : Prop := 0 < r ∧ r * (bendLength + 1) < H.width

variable {H} {r : ℝ}

theorem Small.height_bendAt_lt (hr : H.Small r) {p : Cylinder} (hp : height p < H.width)
    (w : EuclideanSpace ℝ (Fin 2)) : height (bendAt r (p, w)).1 < H.width := by
  rcases le_or_gt (r * bendLength) (height p) with h | h
  · rwa [bendAt_eq_smul (x := (p, w)) hr.1 h]
  · rw [height_bendAt hr.1]
    have h₁ : bendFst (r⁻¹ * height p, w 1) ≤ r⁻¹ * height p + 1 :=
      bendFst_le (p := (r⁻¹ * height p, w 1)) (mul_nonneg (inv_nonneg.2 hr.1.le) (height_nonneg p))
    calc r * bendFst (r⁻¹ * height p, w 1) ≤ r * (r⁻¹ * height p + 1) :=
          mul_le_mul_of_nonneg_left h₁ hr.1.le
      _ = height p + r := by rw [mul_add, mul_inv_cancel_left₀ hr.1.ne', mul_one]
      _ < H.width := by nlinarith [hr.2]

theorem bendMap_collar {p : Cylinder} (hp : height p < H.width) (w : EuclideanSpace ℝ (Fin 2)) :
    H.bendMap r (H.collar p, w) = (H.collar (bendAt r (p, w)).1, (bendAt r (p, w)).2) := by
  have hs : H.collar p ∈ H.region := mem_image_of_mem H.collar hp
  simp only [bendMap, hs, if_true, H.coord_collar hp.le]

/-- Outside the thin collar the bend scales the fibre. -/
theorem bendMap_eq_smul (hr : H.Small r) {x : C.carrier × EuclideanSpace ℝ (Fin 2)}
    (hx : x.1 ∉ H.collar '' {p | height p ≤ r * bendLength}) :
    H.bendMap r x = (x.1, r • x.2) := by
  obtain ⟨s, w⟩ := x
  by_cases hs : s ∈ H.region
  · obtain ⟨p, hp, rfl⟩ := hs
    rw [bendMap_collar hp, bendAt_eq_smul (x := (p, w)) hr.1
      (le_of_not_ge fun h => hx ⟨p, h, rfl⟩)]
  · rw [bendMap, if_neg hs]

theorem Small.thin_subset_region (hr : H.Small r) :
    H.collar '' {p | height p ≤ r * bendLength} ⊆ H.region :=
  image_mono fun p (hp : height p ≤ _) => show height p < _ by nlinarith [hr.1, hr.2]

theorem bendMap_fst_mem_interior (hr : H.Small r) (x : C.carrier × EuclideanSpace ℝ (Fin 2)) :
    (H.bendMap r x).1 ∈ (𝓡∂ 2).interior C.carrier := by
  obtain ⟨s, w⟩ := x
  by_cases hs : s ∈ H.region
  · obtain ⟨p, hp, rfl⟩ := hs
    rw [bendMap_collar hp]
    refine H.collar_mem_interior (hr.height_bendAt_lt hp w) ?_
    rw [height_bendAt hr.1]
    exact bendScaled_fst_pos hr.1 (v := (height p, w 1)) (height_nonneg p)
  · rw [bendMap, if_neg hs]
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).2
      fun h => hs (H.boundary_subset_region h)

theorem injective_bendMap (hr : H.Small r) : Injective (H.bendMap r) := by
  intro x y h
  have key : ∀ x : C.carrier × EuclideanSpace ℝ (Fin 2),
      ((H.bendMap r x).1 ∈ H.region ↔ x.1 ∈ H.region) := fun x => by
    by_cases hs : x.1 ∈ H.region
    · obtain ⟨s, w⟩ := x
      obtain ⟨p, hp, rfl⟩ := hs
      rw [bendMap_collar hp]
      exact iff_of_true (mem_image_of_mem _ (hr.height_bendAt_lt hp w)) (mem_image_of_mem _ hp)
    · rw [bendMap, if_neg hs]
  by_cases hs : x.1 ∈ H.region
  · have ht : y.1 ∈ H.region := (key y).1 (h ▸ (key x).2 hs)
    obtain ⟨s, w⟩ := x
    obtain ⟨t, v⟩ := y
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨q, hq, rfl⟩ := ht
    rw [bendMap_collar hp, bendMap_collar hq] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injective_bendAt hr.1 (Prod.ext
      (H.injOn_collar (hr.height_bendAt_lt hp w).le (hr.height_bendAt_lt hq v).le h₁) h₂))
    rfl
  · have ht : y.1 ∉ H.region := fun ht => hs ((key x).1 (h ▸ (key y).2 ht))
    rw [bendMap, if_neg hs, bendMap, if_neg ht] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (smul_right_injective _ hr.1.ne' h₂)

theorem eventuallyEq_bendMap_collar {x : C.carrier × EuclideanSpace ℝ (Fin 2)}
    (hx : x.1 ∈ H.region) :
    H.bendMap r =ᶠ[𝓝 x] Prod.map H.collar id ∘ bendAt r ∘ Prod.map H.coord id := by
  filter_upwards [(H.isOpen_region.preimage continuous_fst).mem_nhds hx] with y hy
  simp only [bendMap, if_pos (show y.1 ∈ H.region from hy)]
  rfl

theorem eventuallyEq_bendMap_smul (hr : H.Small r) {x : C.carrier × EuclideanSpace ℝ (Fin 2)}
    (hx : x.1 ∉ H.region) :
    H.bendMap r =ᶠ[𝓝 x] fun y => (y.1, r • y.2) := by
  have : T2Space C.carrier := C.surface.isOfType.t2Space
  have hclosed : IsClosed (H.collar '' {p | height p ≤ r * bendLength}) :=
    ((isCompact_height_le _).image H.contMDiff_collar.continuous).isClosed
  filter_upwards [(hclosed.isOpen_compl.preimage continuous_fst).mem_nhds
    fun h => hx (hr.thin_subset_region h)] with y hy
  exact bendMap_eq_smul hr hy

theorem contMDiff_bendMap (hr : H.Small r) :
    ContMDiff ((𝓡∂ 2).prod (𝓡 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ (H.bendMap r) := fun x => by
  by_cases hs : x.1 ∈ H.region
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_bendMap_collar hs)
    exact ((H.contMDiff_collar.prodMap contMDiff_id).contMDiffAt.comp x
      (((contMDiff_bendAt hr.1).contMDiffAt).comp x
        ((H.contMDiffAt_coord hs).prodMap contMDiffAt_id)))
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_bendMap_smul hr hs)
    exact (contMDiff_fst.prodMk
      (((contDiff_id (n := ∞)).const_smul r).contMDiff.comp contMDiff_snd)).contMDiffAt

theorem injective_mfderiv_bendMap (hr : H.Small r) (x : C.carrier × EuclideanSpace ℝ (Fin 2)) :
    Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) ((𝓡∂ 2).prod (𝓡 2)) (H.bendMap r) x) := by
  by_cases hs : x.1 ∈ H.region
  · rw [(eventuallyEq_bendMap_collar hs).mfderiv_eq]
    obtain ⟨s, w⟩ := x
    obtain ⟨p, hp, rfl⟩ := hs
    have hcd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) H.coord (H.collar p) :=
      (H.contMDiffAt_coord (mem_image_of_mem _ hp)).mdifferentiableAt (by simp)
    have hq := hr.height_bendAt_lt (p := H.coord (H.collar p))
      (H.height_coord_lt (mem_image_of_mem _ hp)) w
    have hcol : ∀ q, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) H.collar q := fun q =>
      (H.contMDiff_collar q).mdifferentiableAt (by simp)
    have hb : MDifferentiableAt (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2))
        (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2)) (bendAt r)
        (Prod.map H.coord id (H.collar p, w)) :=
      (contMDiff_bendAt hr.1 _).mdifferentiableAt (by simp)
    rw [mfderiv_comp (H.collar p, w) (g := Prod.map H.collar id)
        (f := bendAt r ∘ Prod.map H.coord id) ((hcol _).prodMap mdifferentiableAt_id)
        (hb.comp (H.collar p, w) (hcd.prodMap mdifferentiableAt_id)),
      mfderiv_comp (H.collar p, w) (g := bendAt r) (f := Prod.map H.coord id) hb
        (hcd.prodMap mdifferentiableAt_id),
      mfderiv_prodMap (hcol _) mdifferentiableAt_id, mfderiv_prodMap hcd mdifferentiableAt_id]
    refine ((injective_mfderiv_of_eventually_leftInverse (hcol _) ?_
      (H.eventually_coord_collar hq)).prodMap ?_).comp ((injective_mfderiv_bendAt hr.1 _).comp
        ((injective_mfderiv_of_eventually_leftInverse hcd (hcol _) ?_).prodMap ?_))
    · exact (H.contMDiffAt_coord (mem_image_of_mem _ hq)).mdifferentiableAt (by simp)
    · rw [mfderiv_id]; exact injective_id
    · filter_upwards [H.isOpen_region.mem_nhds (mem_image_of_mem _ hp)] with t ht
      exact H.collar_coord ht
    · rw [mfderiv_id]; exact injective_id
  · rw [(eventuallyEq_bendMap_smul hr hs).mfderiv_eq]
    refine injective_mfderiv_of_eventually_leftInverse (ψ := fun y => (y.1, r⁻¹ • y.2))
      (mdifferentiableAt_fst.prodMk ((((contDiff_id (n := ∞)).const_smul r).contMDiff.comp
        contMDiff_snd).mdifferentiableAt (by simp)))
      (mdifferentiableAt_fst.prodMk ((((contDiff_id (n := ∞)).const_smul r⁻¹).contMDiff.comp
        contMDiff_snd).mdifferentiableAt (by simp)))
      (.of_forall fun y => Prod.ext rfl (inv_smul_smul₀ hr.1.ne' y.2))

/-- The fibre coordinates of bent points of the unit tube are at most `5 r`. -/
theorem norm_bendMap_snd_le (hr : H.Small r) {x : C.carrier × EuclideanSpace ℝ (Fin 2)}
    (hx : x.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : ‖(H.bendMap r x).2‖ ≤ 5 * r := by
  rw [mem_closedBall_zero_iff] at hx
  have hcoord : ∀ i, |x.2 i| ≤ 1 := fun i => (PiLp.norm_apply_le x.2 i).trans hx
  rw [bendMap]
  split_ifs with hs
  · set b := bendSnd (r⁻¹ * height (H.coord x.1), x.2 1)
    have hb : |b| ≤ 4 := abs_bendSnd_le (p := (r⁻¹ * height (H.coord x.1), x.2 1))
      (mul_nonneg (inv_nonneg.2 hr.1.le) (height_nonneg _)) (hcoord 1)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by linarith [hr.1], ?_⟩
    simp only [bendAt, bendScaled, bend, Fin.sum_univ_two, Real.norm_eq_abs, Prod.smul_mk,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
    have h0 := sq_le_sq.2 ((hcoord 0).trans_eq abs_one.symm)
    have hb2 := sq_le_sq.2 (hb.trans_eq (abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).symm)
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg r),
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg r), sq_nonneg r]
  · rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, norm_nonneg x.2]

end Hinge

end TopologicalFour.Thickening
