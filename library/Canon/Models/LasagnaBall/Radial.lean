/-
Radial diagrams: the framed product of a link with an interval in a shell of the 4-ball.
-/
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Models.RingDiagram

/-!
# Radial diagrams exist

For a framed link `L` in the 3-sphere and `0 < r < 1`, the annuli `ρ • p`, `r ≤ ρ ≤ 1`, over the
points `p` of `L`, oriented by (outwards, along `L`) and framed by the scaled field of `L`, form a
diagram from `L` to itself over the ball of radius `r`.  Each annulus is the ring between the
radii `1/2` and `1`, stretched along the rays.

## Main results

* `Lasagna.Diagram.exists_isRadial`: the diagram exists.
-/

open scoped Manifold ContDiff Canon.Models.Annulus RealInnerProductSpace
open Metric Module Canon.Models.Annulus Filter Topology

noncomputable section

namespace Lasagna.RadialDiagram

open SeifertSurface.Hemisphere (E2 E4)
open Lasagna.Ring (spread)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The inclusion of the sphere, on tangent vectors. -/
theorem tangentMap_coe (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => (q : E4)) v =
      ⟨(v.proj : E4), sphereVec v⟩ := rfl

/-- A scaling of `ℝ⁴`, on tangent vectors. -/
theorem tangentMap_smul (t : ℝ) (x u : E4) :
    tangentMap (𝓡 4) (𝓡 4) (fun q : E4 => t • q) (⟨x, u⟩ : TangentBundle (𝓡 4) E4) =
      ⟨t • x, t • u⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡 4) (𝓡 4) (fun q : E4 => t • q) x u = t • u
  have h : HasFDerivAt (fun q : E4 => t • q) (t • ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  exact DFunLike.congr_fun h.hasMFDerivAt.mfderiv u

/-! ### The stretch along the rays -/

/-- The factor that takes the radii `[1/2, 1]` affinely onto `[r, 1]`. -/
def factor (r : ℝ) (y : E4) : ℝ := 2 - 2 * r + (2 * r - 1) * ‖y‖⁻¹

/-- The radius of the point of height `s` in the product. -/
def radius (r : ℝ) (x : Ann) : ℝ := r + (1 - r) * (x.2 : ℝ)

theorem factor_smul (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : E4} (hp : ‖p‖ = 1) :
    factor r (ρ • p) * ρ = (2 - 2 * r) * ρ + (2 * r - 1) := by
  rw [factor, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos hρ, add_mul, mul_assoc,
    inv_mul_cancel₀ hρ.ne', mul_one]

theorem contDiffAt_factor (r : ℝ) {y : E4} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (factor r) y :=
  contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)))

/-- The product of the curve or field `g` with `[r, 1]`. -/
def collar (r : ℝ) (g : ℝ → E4) (x : Ann) : E4 := radius r x • g (2 * Real.pi * L 0 x.1)

/-- A curve of the sphere with nowhere vanishing velocity. -/
structure IsRegularCurve (c : ℝ → E4) : Prop where
  periodic : Function.Periodic c (2 * Real.pi)
  contDiff : ContDiff ℝ ∞ c
  norm_eq : ∀ t, ‖c t‖ = 1
  inner_deriv : ∀ t, ⟪c t, deriv c t⟫ = 0
  deriv_ne : ∀ t, deriv c t ≠ 0

variable {r : ℝ} {c N : ℝ → E4}

/-! ### One annulus -/

theorem spread_eq_smul (x : Ann) :
    spread c x = ((1 + (x.2 : ℝ)) / 2) • c (2 * Real.pi * L 0 x.1) := rfl

theorem spread_ne (hc : IsRegularCurve c) (x : Ann) : spread c x ≠ 0 := by
  rw [spread_eq_smul, ← norm_ne_zero_iff, norm_smul, hc.norm_eq, mul_one, norm_ne_zero_iff]
  linarith [x.2.2.1]

theorem collar_eq (hc : IsRegularCurve c) (g : ℝ → E4) (x : Ann) :
    collar r g x = factor r (spread c x) • spread g x := by
  rw [spread_eq_smul, spread_eq_smul, smul_smul,
    factor_smul r (by linarith [x.2.2.1]) (hc.norm_eq _), collar, radius]
  ring_nf

theorem contMDiff_collar (hc : IsRegularCurve c) (hN : Function.Periodic N (2 * Real.pi))
    (hN' : ContDiff ℝ ∞ N) : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (collar r N) := fun x => by
  rw [show collar r N = fun x => factor r (spread c x) • spread N x from funext (collar_eq hc N)]
  exact (((contDiffAt_factor r (spread_ne hc x)).contMDiffAt).comp x
    (Ring.contMDiff_spread hc.periodic hc.contDiff x)).smul (Ring.contMDiff_spread hN hN' x)

/-- The differential of the product of a curve with `[r, 1]`. -/
theorem mfderiv_collar (hc : IsRegularCurve c) (x : Ann) (v : E2) :
    mfderiv (𝓡∂ 2) (𝓡 4) (collar r c) x v =
      (Ring.sign x * v 0 * (1 - r)) • c (2 * Real.pi * L 0 x.1) +
        (Ring.sign x * v 1 * (2 * Real.pi) * radius r x) •
          deriv c (2 * Real.pi * L 0 x.1) := by
  set t₀ := 2 * Real.pi * L 0 x.1
  set ρ := (1 + (x.2 : ℝ)) / 2 with hρ
  have hρ0 : 0 < ρ := by simp only [hρ]; linarith [x.2.2.1]
  let f : E4 → E4 := fun y => factor r y • y
  have hd : HasFDerivAt f (fderiv ℝ f (spread c x)) (spread c x) :=
    (((contDiffAt_factor r (spread_ne hc x)).smul contDiffAt_id).differentiableAt
      (by simp)).hasFDerivAt
  have hray : fderiv ℝ f (spread c x) (c t₀) = (2 - 2 * r) • c t₀ := by
    have h0 : HasDerivAt (fun s : ℝ => s • c t₀) (c t₀) ρ := by
      simpa using (hasDerivAt_id ρ).smul_const (c t₀)
    have h1 : HasDerivAt (fun s : ℝ => f (s • c t₀)) (fderiv ℝ f (spread c x) (c t₀)) ρ :=
      hd.comp_hasDerivAt_of_eq ρ h0 (by rfl)
    have h2 : HasDerivAt (fun s : ℝ => f (s • c t₀)) ((2 - 2 * r) • c t₀) ρ := by
      have h := (((hasDerivAt_id ρ).const_mul (2 - 2 * r)).add_const (2 * r - 1)).smul_const (c t₀)
      simp only [mul_one, id_eq] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hρ0] with s hs
      simp only [f, smul_smul, factor_smul r hs (hc.norm_eq t₀)]
    exact h1.unique h2
  have htan : ρ • fderiv ℝ f (spread c x) (deriv c t₀) =
      ((2 - 2 * r) * ρ + (2 * r - 1)) • deriv c t₀ := by
    have hd' := ((hc.contDiff.differentiable (by simp)) t₀).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => f (ρ • c s))
        (fderiv ℝ f (spread c x) (ρ • deriv c t₀)) t₀ :=
      hd.comp_hasDerivAt_of_eq t₀ (hd'.const_smul ρ) (by rfl)
    have h2 : HasDerivAt (fun s : ℝ => f (ρ • c s))
        (((2 - 2 * r) * ρ + (2 * r - 1)) • deriv c t₀) t₀ := by
      refine (hd'.const_smul _).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [f, Pi.smul_apply, smul_smul, factor_smul r hρ0 (hc.norm_eq s)]
    rw [← map_smul]
    exact h1.unique h2
  have h := (hd.hasMFDerivAt.comp x ((Ring.contMDiff_spread hc.periodic hc.contDiff x
    ).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show collar r c = f ∘ spread c from funext (collar_eq hc c), h,
    Ring.mfderiv_spread hc.periodic hc.contDiff]
  change fderiv ℝ f (spread c x) (Ring.dSpread c x v) = _
  rw [Ring.dSpread_apply hc.periodic hc.contDiff, map_add, map_smul, map_smul, hray, smul_smul,
    mul_smul (Ring.sign x * v 1 * (2 * Real.pi)) ρ, htan, smul_smul]
  congr 2
  · ring
  · simp only [hρ, radius]; ring

theorem radius_mem (h1 : r < 1) (x : Ann) : radius r x ∈ Set.Icc r 1 := by
  constructor <;> unfold radius <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) x.2.2.1,
      mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 x.2.2.2)]

theorem independent (hc : IsRegularCurve c) (t : ℝ) {a b : ℝ}
    (h : a • c t + b • deriv c t = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪c t, z⟫) h
    simpa [inner_add_right, real_inner_smul_right, hc.norm_eq, hc.inner_deriv] using this
  rw [ha, zero_smul, zero_add] at h
  exact ⟨ha, (smul_eq_zero.1 h).resolve_right (hc.deriv_ne t)⟩

/-- A height for every radius, over the angle `t`. -/
theorem exists_radius (h1 : r < 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc r 1) (t : ℝ) :
    ∃ x : Ann, radius r x = ρ ∧
      ∀ g : ℝ → E4, Function.Periodic g (2 * Real.pi) → g (2 * Real.pi * L 0 x.1) = g t := by
  obtain ⟨x, hx, hg⟩ := Ring.exists_height
    (ρ := (1 + (ρ - r) / (1 - r)) / 2)
    ⟨by linarith [div_nonneg (sub_nonneg.2 hρ.1) (sub_nonneg.2 h1.le)],
      by linarith [(div_le_one (sub_pos.2 h1)).2 (by linarith [hρ.2] : ρ - r ≤ 1 - r)]⟩ t
  refine ⟨x, ?_, fun g hg' => (hg g hg').2⟩
  rw [radius, show (x.2 : ℝ) = (ρ - r) / (1 - r) by linarith,
    mul_div_cancel₀ _ (sub_pos.2 h1).ne']
  ring

/-! ### The surface over a link -/

variable {n : ℕ}

/-- The annuli over the components, as one map. -/
def collars (r : ℝ) (c : Fin n → ℝ → E4) (q : Manifold.Sheets (Fin n) Ann) : E4 :=
  collar r (c (Manifold.Sheets.index q)) (Manifold.Sheets.proj q)

variable {c N : Fin n → ℝ → E4}

theorem collars_eventuallyEq (q : Manifold.Sheets (Fin n) Ann) :
    collars r c =ᶠ[𝓝 q] collar r (c (Manifold.Sheets.index q)) ∘ Manifold.Sheets.proj := by
  filter_upwards [(Manifold.Sheets.isOpen_index (Manifold.Sheets.index q)).mem_nhds rfl]
    with q' hq'
  show collar r (c (Manifold.Sheets.index q')) _ = _
  rw [show Manifold.Sheets.index q' = Manifold.Sheets.index q from hq']
  rfl

theorem contMDiff_collars (hc : ∀ i, IsRegularCurve (c i))
    (hN : ∀ i, Function.Periodic (N i) (2 * Real.pi)) (hN' : ∀ i, ContDiff ℝ ∞ (N i)) :
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (collars r N) := fun q =>
  ((contMDiff_collar (hc (Manifold.Sheets.index q)) (hN _) (hN' _)).contMDiffAt.comp q
    Manifold.Sheets.isLocalDiffeomorph_proj.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (collars_eventuallyEq q)

theorem bijective_mfderiv_proj (q : Manifold.Sheets (Fin n) Ann) :
    Function.Bijective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Manifold.Sheets.proj : Manifold.Sheets (Fin n) Ann → Ann) q) :=
  ((Manifold.Sheets.isLocalDiffeomorph_proj (ι := Fin n) (N := Ann) (I := 𝓡∂ 2)
    (n := ∞)).mfderivToContinuousLinearEquiv (by simp) q).bijective

/-- Every annulus is oriented as the model. -/
def orientation (n : ℕ) : Manifold.Orientation (𝓡∂ 2) (Manifold.Sheets (Fin n) Ann) :=
  Ring.orientation.comap Manifold.Sheets.proj
    (Manifold.Sheets.isLocalDiffeomorph_proj.contMDiff) bijective_mfderiv_proj

theorem mfderiv_collars (hc : ∀ i, IsRegularCurve (c i)) (q : Manifold.Sheets (Fin n) Ann)
    (v : TangentSpace (𝓡∂ 2) q) :
    mfderiv (𝓡∂ 2) (𝓡 4) (collars r c) q v =
      mfderiv (𝓡∂ 2) (𝓡 4) (collar r (c (Manifold.Sheets.index q))) (Manifold.Sheets.proj q)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Manifold.Sheets.proj q v) := by
  rw [(collars_eventuallyEq q).mfderiv_eq, mfderiv_comp q
    ((contMDiff_collar (r := r) (hc (Manifold.Sheets.index q)) (hc _).periodic
      (hc _).contDiff).mdifferentiableAt (by simp))
    ((Manifold.Sheets.isLocalDiffeomorph_proj (I := 𝓡∂ 2) (n := ∞)).contMDiff.mdifferentiableAt
      (by simp))]
  rfl

/-- A positive basis of the model gives one of the annulus over a component. -/
theorem exists_basis (x : Ann) (i : Fin n) {a b : ℝ} (h : 0 < a * b) :
    ∃ B : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Manifold.Sheets.mk i x)),
      B.orientation = _root_.Orientation.reindex ℝ
        (TangentSpace (𝓡∂ 2) (Manifold.Sheets.mk i x))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        ((orientation n).toFun (Manifold.Sheets.mk i x)) ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) Manifold.Sheets.proj (Manifold.Sheets.mk i x) (B 0) =
        Ring.vec2 a 0 ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) Manifold.Sheets.proj (Manifold.Sheets.mk i x) (B 1) =
        Ring.vec2 0 b := by
  obtain ⟨B, hB, h0, h1⟩ := Ring.exists_basis x h
  obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap Ring.orientation
    (Manifold.Sheets.proj : Manifold.Sheets (Fin n) Ann → Ann)
    (Manifold.Sheets.isLocalDiffeomorph_proj.contMDiff) bijective_mfderiv_proj
    (Manifold.Sheets.mk i x)
  let T : E2 ≃ₗ[ℝ] E2 := A
  let B' : Basis (Fin 2) ℝ E2 := B
  let C : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Manifold.Sheets.mk i x)) := B'.map T.symm
  refine ⟨C, ?_, ?_, ?_⟩
  · let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    have hB' : B'.orientation = _root_.Orientation.reindex ℝ E2 e (Ring.orientation.toFun x) := hB
    have hT : _root_.Orientation.map _ T ((orientation n).toFun (Manifold.Sheets.mk i x)) =
        Ring.orientation.toFun x := hA'
    change (B'.map T.symm).orientation =
      _root_.Orientation.reindex ℝ E2 e ((orientation n).toFun (Manifold.Sheets.mk i x))
    have h2 : ∀ b : Basis (Fin 2) ℝ E2,
        b.orientation = _root_.Orientation.reindex ℝ E2 e (b.reindex e.symm).orientation :=
      fun b => by
        rw [← Basis.orientation_reindex]
        exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => by simp)
    rw [h2] at hB'
    rw [h2, show (B'.map T.symm).reindex e.symm = (B'.reindex e.symm).map T.symm from
      Basis.eq_of_apply_eq fun k => by simp, Basis.orientation_map,
      (_root_.Orientation.reindex ℝ E2 e).injective hB', ← hT]
    refine congrArg _ ?_
    exact (_root_.Orientation.map _ T).symm_apply_apply _
  · rw [← hA]
    change T ((B'.map T.symm) 0) = _
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact h0
  · rw [← hA]
    change T ((B'.map T.symm) 1) = _
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact h1

/-- The annuli over regular curves with nowhere tangent fields as one surface. -/
theorem exists_surface (h0 : 0 < r) (h1 : r < 1) (hc : ∀ i, IsRegularCurve (c i))
    (hN : ∀ i, Function.Periodic (N i) (2 * Real.pi)) (hN' : ∀ i, ContDiff ℝ ∞ (N i))
    (hne : ∀ i t (a b : ℝ), N i t ≠ a • c i t + b • deriv (c i) t)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ S : Surface (𝓡 4) E4,
      S.carrier = {z | ∃ i t, ∃ ρ ∈ Set.Icc r 1, z = ρ • c i t} ∧
      S.normal = {z | ∃ i t, ∃ ρ ∈ Set.Icc r 1, z = ⟨ρ • c i t, ρ • N i t⟩} ∧
      S.boundary = {z | ∃ i t, z = c i t ∨ z = r • c i t} ∧
      ∀ i t (l : ℝ), 0 < l →
        (⟨c i t, c i t⟩, ⟨c i t, l • deriv (c i) t⟩) ∈ S.frames ∧
        (⟨r • c i t, r • c i t⟩, ⟨r • c i t, r • l • deriv (c i) t⟩) ∈ S.frames := by
  have hpos : ∀ x, 0 < radius r x := fun x => h0.trans_le (radius_mem h1 x).1
  have hC : ∀ i, Function.Periodic (c i) (2 * Real.pi) := fun i => (hc i).periodic
  have hinjective : Function.Injective (collars r c) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change radius r x • c i (2 * Real.pi * L 0 x.1) =
      radius r y • c j (2 * Real.pi * L 0 y.1) at h
    have h2 := congrArg norm h
    simp only [norm_smul, (hc i).norm_eq, (hc j).norm_eq, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos _)] at h2
    rw [h2] at h
    obtain ⟨rfl, k, hk⟩ := hinj i j _ _ (smul_right_injective E4 (hpos y).ne' h)
    have hL : L 0 x.1 = L 0 y.1 + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    refine congrArg (Manifold.Sheets.mk i) (Prod.ext ?_ (Subtype.ext ?_))
    · rw [← coe_L 0 x.1, ← coe_L 0 y.1, hL, AddCircle.coe_add, intCast_circ, add_zero]
    · exact mul_left_cancel₀ (sub_pos.2 h1).ne' (add_left_cancel h2)
  let F : Manifold.Sheets (Fin n) Ann → TangentBundle (𝓡 4) E4 := fun q =>
    ⟨collars r c q, collars r N q⟩
  have hF : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ F := fun q => by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiff_collars (r := r) hc hC (fun i => (hc i).contDiff) q,
      (contMDiff_collars (r := r) hc hN hN' q).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [F])⟩
  let S : Surface (𝓡 4) E4 :=
    { carrier := Set.range (collars r c)
      boundary := collars r c '' (𝓡∂ 2).boundary (Manifold.Sheets (Fin n) Ann)
      frames := {w | ∃ (q : Manifold.Sheets (Fin n) Ann)
          (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) q)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) ((orientation n).toFun q) ∧
        w = (⟨collars r c q, mfderiv (𝓡∂ 2) (𝓡 4) (collars r c) q (b 0)⟩,
          ⟨collars r c q, mfderiv (𝓡∂ 2) (𝓡 4) (collars r c) q (b 1)⟩)}
      normal := Set.range F
      exists_parametrization' := by
        refine ⟨Manifold.Sheets (Fin n) Ann, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, orientation n, _, _,
          contMDiff_collars hc hC (fun i => (hc i).contDiff), hinjective, fun q u v h => ?_, hF,
          fun _ => rfl, fun q v h => ?_, rfl, rfl, rfl, rfl⟩
        · rw [mfderiv_collars hc, mfderiv_collars hc] at h
          refine (bijective_mfderiv_proj q).1 ?_
          generalize mfderiv (𝓡∂ 2) (𝓡∂ 2) Manifold.Sheets.proj q u = u' at h ⊢
          generalize mfderiv (𝓡∂ 2) (𝓡∂ 2) Manifold.Sheets.proj q v = v' at h ⊢
          have h' := sub_eq_zero.2 h
          erw [← map_sub] at h'
          rw [← sub_eq_zero]
          generalize u' - v' = w at h' ⊢
          erw [mfderiv_collar (hc _) _ w] at h'
          obtain ⟨e0, e1⟩ := independent (hc _) _ h'
          refine PiLp.ext (fun j => ?_ : ∀ j : Fin 2, (show E2 from w) j = (0 : E2) j)
          fin_cases j
          · simpa [Ring.sign_ne, (sub_pos.2 h1).ne'] using e0
          · simpa [Ring.sign_ne, Real.pi_ne_zero, (hpos _).ne'] using e1
        · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
          rw [mfderiv_collars hc] at h2
          erw [mfderiv_collar (hc _)] at h2
          have h3 := congrArg (fun z : E4 => (radius r (Manifold.Sheets.proj q))⁻¹ • z)
            (show (radius r (Manifold.Sheets.proj q) •
              N (Manifold.Sheets.index q) (2 * Real.pi * L 0 (Manifold.Sheets.proj q).1) : E4) = _
              from h2)
          beta_reduce at h3
          rw [inv_smul_smul₀ (hpos _).ne'] at h3
          erw [smul_add, smul_smul, smul_smul] at h3
          exact hne _ _ _ _ h3 }
  refine ⟨S, ?_, ?_, ?_, fun i t l hl => ?_⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨_, _, _, radius_mem h1 _, rfl⟩
    · rintro ⟨i, t, ρ, hρ, rfl⟩
      obtain ⟨x, hx, hg⟩ := exists_radius h1 hρ t
      exact ⟨Manifold.Sheets.mk i x, by
        change radius r x • c i (2 * Real.pi * L 0 x.1) = _
        rw [hx, hg _ (hC i)]⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨_, _, _, radius_mem h1 _, rfl⟩
    · rintro ⟨i, t, ρ, hρ, rfl⟩
      obtain ⟨x, hx, hg⟩ := exists_radius h1 hρ t
      refine ⟨Manifold.Sheets.mk i x, ?_⟩
      change (⟨radius r x • c i (2 * Real.pi * L 0 x.1),
        radius r x • N i (2 * Real.pi * L 0 x.1)⟩ : TangentBundle (𝓡 4) E4) = _
      rw [hx, hg _ (hC i), hg _ (hN i)]
  · change collars r c '' _ = _
    rw [← (Manifold.Sheets.isLocalDiffeomorph_proj (ι := Fin n) (N := Ann) (I := 𝓡∂ 2)
      (n := ∞)).preimage_boundary (by simp), boundary_ann]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Manifold.Sheets.index q, 2 * Real.pi * L 0 (Manifold.Sheets.proj q).1, ?_⟩
      rcases hq with hq | hq
      · exact Or.inr (by simp [collars, collar, radius, hq])
      · exact Or.inl (by simp [collars, collar, radius, hq])
    · rintro ⟨i, t, rfl | rfl⟩
      · obtain ⟨x, hx, hg⟩ := exists_radius h1 (ρ := 1) ⟨h1.le, le_rfl⟩ t
        refine ⟨Manifold.Sheets.mk i x, Or.inr ?_, ?_⟩
        · refine mul_left_cancel₀ (sub_pos.2 h1).ne' ?_
          change (1 - r) * (x.2 : ℝ) = _
          rw [radius] at hx
          linarith
        · change radius r x • c i (2 * Real.pi * L 0 x.1) = _
          rw [hx, hg _ (hC i), one_smul]
      · obtain ⟨x, hx, hg⟩ := exists_radius h1 (ρ := r) ⟨le_rfl, h1.le⟩ t
        refine ⟨Manifold.Sheets.mk i x, Or.inl ?_, ?_⟩
        · refine mul_left_cancel₀ (sub_pos.2 h1).ne' ?_
          change (1 - r) * (x.2 : ℝ) = _
          rw [radius] at hx
          linarith
        · change radius r x • c i (2 * Real.pi * L 0 x.1) = _
          rw [hx, hg _ (hC i)]
  · have hfr : ∀ (x : Ann) (a b : ℝ) (z u w : E4), 0 < a * b → collar r (c i) x = z →
        (Ring.sign x * a * (1 - r)) • c i (2 * Real.pi * L 0 x.1) = u →
        (Ring.sign x * b * (2 * Real.pi) * radius r x) •
          deriv (c i) (2 * Real.pi * L 0 x.1) = w →
        ((⟨z, u⟩, ⟨z, w⟩) : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4) ∈ S.frames := by
      rintro x a b z u w hab rfl rfl rfl
      obtain ⟨B, hB, e0, e1⟩ := exists_basis (n := n) x i hab
      refine ⟨Manifold.Sheets.mk i x, B, hB, ?_⟩
      rw [mfderiv_collars hc, mfderiv_collars hc, e0, e1]
      erw [mfderiv_collar (hc _), mfderiv_collar (hc _)]
      simp [collars, Manifold.Sheets.index, Manifold.Sheets.proj, Manifold.Sheets.mk]
    have hd : Function.Periodic (deriv (c i)) (2 * Real.pi) := Ring.deriv_periodic (hC i)
    have hr1 : 1 - r ≠ 0 := (sub_pos.2 h1).ne'
    constructor
    · obtain ⟨x, hx, hg⟩ := exists_radius h1 (ρ := 1) ⟨h1.le, le_rfl⟩ t
      have hs : Ring.sign x = -1 := if_pos <| decide_eq_true <| by
        rw [radius] at hx
        nlinarith [x.2.2.2, sub_pos.2 h1]
      refine hfr x (-(1 - r)⁻¹) (-(l / (2 * Real.pi))) _ _ _
        (by rw [neg_mul_neg]; exact mul_pos (inv_pos.2 (sub_pos.2 h1)) (by positivity)) ?_ ?_ ?_
      · rw [collar, hx, hg _ (hC i), one_smul]
      · rw [hs, hg _ (hC i), neg_mul_neg, one_mul, inv_mul_cancel₀ hr1, one_smul]
      · rw [hs, hx, hg _ hd, neg_mul_neg, one_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', mul_one]
    · obtain ⟨x, hx, hg⟩ := exists_radius h1 (ρ := r) ⟨le_rfl, h1.le⟩ t
      have hs : Ring.sign x = 1 := if_neg <| ne_of_eq_of_ne (decide_eq_false (by
        rw [radius] at hx
        nlinarith [sub_pos.2 h1])) Bool.false_ne_true
      refine hfr x (r * (1 - r)⁻¹) (l / (2 * Real.pi)) _ _ _
        (mul_pos (mul_pos h0 (inv_pos.2 (sub_pos.2 h1))) (by positivity)) ?_ ?_ ?_
      · rw [collar, hx, hg _ (hC i)]
      · rw [hs, hg _ (hC i), one_mul, mul_assoc, inv_mul_cancel₀ hr1, mul_one]
      · rw [hs, hx, hg _ hd, one_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', smul_smul,
          mul_comm l r]

/-- The curves, fields and vectors of a link in `ℝ⁴`. -/
theorem exists_curves (L : SphereLink) :
    ∃ (n : ℕ) (c N : Fin n → ℝ → E4), (∀ i, IsRegularCurve (c i)) ∧
      (∀ i, Function.Periodic (N i) (2 * Real.pi)) ∧ (∀ i, ContDiff ℝ ∞ (N i)) ∧
      (∀ i t (a b : ℝ), N i t ≠ a • c i t + b • deriv (c i) t) ∧
      (∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ v ∈ L.tangents, ∃ i t, ∃ l : ℝ, 0 < l ∧ (v.proj : E4) = c i t ∧
        sphereVec v = l • deriv (c i) t) ∧
      Subtype.val '' L.carrier = {z | ∃ i t, z = c i t} ∧
      (fun v => ((v.proj : E4), sphereVec v)) '' L.framing = {w | ∃ i t, w = (c i t, N i t)} := by
  obtain ⟨n, K, ν, hν, hper, hproj, htan, hT, hF⟩ := L.exists_parametrization'
  let c : Fin n → ℝ → E4 := fun i t => (K i t : E4)
  let N : Fin n → ℝ → E4 := fun i t => sphereVec (ν i t)
  have hK : ∀ i, MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) (K i) := fun i =>
    (K.contMDiff i).mdifferentiable (by simp)
  have hderiv : ∀ i t (a : ℝ),
      sphereVec ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)⟩ = a • deriv (c i) t :=
    fun i t a => by
    have h := mfderiv_comp t ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)
      (hK i t)
    rw [show ((↑) : sphere (0 : E4) 1 → E4) ∘ K i = c i from rfl, mfderiv_eq_fderiv] at h
    have h2 := congrArg (fun φ => φ (1 : ℝ)) h
    change mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (K i t) _ = _
    rw [map_smul, ← fderiv_apply_one_eq_deriv]
    exact congrArg (a • ·) h2.symm
  have hcd : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞)).comp (K.contMDiff i))
  refine ⟨n, c, N, fun i => ⟨fun t => congrArg Subtype.val (K.periodic i t), hcd i,
    fun t => norm_eq_of_mem_sphere _, fun t => ?_, fun t h => ?_⟩,
    fun i t => congrArg sphereVec (hper i t), fun i => ?_, fun i t a b h => ?_,
    fun i j s t h => K.injective (Subtype.ext h), fun v hv => ?_, ?_, ?_⟩
  · rw [← one_smul ℝ (deriv (c i) t), ← hderiv i t 1]
    exact Ring.inner_coe _ _
  · rw [← one_smul ℝ (deriv (c i) t), ← hderiv i t 1] at h
    refine K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
    exact (one_smul ℝ _).symm.trans
      (injective_mvfderiv_subtypeVal_sphere (n := 3) (K i t) (h.trans (map_zero _).symm))
  · exact contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4)).comp
      (((contMDiff_coe_sphere (m := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp (hν i)))
  · have ha : a = 0 := by
      have hN0 : ⟪c i t, N i t⟫ = 0 := by
        change ⟪((K i t : sphere (0 : E4) 1) : E4), sphereVec (ν i t)⟫ = 0
        rw [← hproj i t]
        exact Ring.inner_coe _ _
      have hd0 : ⟪c i t, deriv (c i) t⟫ = 0 := by
        rw [← one_smul ℝ (deriv (c i) t), ← hderiv i t 1]
        exact Ring.inner_coe _ _
      have hnorm : ‖c i t‖ = 1 := norm_eq_of_mem_sphere _
      have := congrArg (fun z => ⟪c i t, z⟫) h
      simp [inner_add_right, real_inner_smul_right, hnorm, hd0, hN0] at this
      exact this.symm
    rw [ha, zero_smul, zero_add, ← hderiv] at h
    have hp := hproj i t
    change sphereVec (ν i t) = _ at h
    have hne := htan i t b
    generalize ν i t = w at h hp hne
    obtain ⟨p, u⟩ := w
    subst hp
    exact hne (congrArg (Bundle.TotalSpace.mk _)
      (injective_mvfderiv_subtypeVal_sphere (n := 3) (K i t) h))
  · rw [hT] at hv
    obtain ⟨i, t, l, hl, rfl⟩ := hv
    exact ⟨i, t, l, hl, rfl, hderiv i t l⟩
  · ext z
    simp only [OrientedFramedLink.carrier, hT]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩, rfl⟩; exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩; exact ⟨_, ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩, rfl⟩
  · rw [hF]
    ext w
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, Prod.ext (congrArg Subtype.val (hproj i t)) rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, Prod.ext (congrArg Subtype.val (hproj i t)) rfl⟩

end Lasagna.RadialDiagram

namespace Lasagna.Diagram

open RadialDiagram SeifertSurface.Hemisphere

/-- **The product of a framed link with `[r, 1]`** is a radial diagram over the ball of radius
`r`. -/
theorem exists_isRadial (L : SphereLink) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ D : Diagram (fun _ : Unit => L) L, D.IsRadial ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q := by
  obtain ⟨n, c, N, hc, hN, hN', hne, hinj, htan, hcar, hfra⟩ := exists_curves L
  obtain ⟨S, hScar, hSnor, hSbd, hSfr⟩ := exists_surface h0 h1 hc hN hN' hne hinj
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 r h0
  have hb : ∀ q, b.toFun q = r • q := fun q => by simp [b, Ball.affine]
  have hbs : b.sphereMap = fun q : sphere (0 : E4) 1 => r • (q : E4) := funext fun q => hb q
  have hcurve : ∀ {i t}, ∃ p ∈ L.carrier, (p : E4) = c i t := fun {i t} =>
    (Set.ext_iff.1 hcar (c i t)).2 ⟨i, t, rfl⟩
  have hpoint : ∀ p ∈ L.carrier, ∃ i t, (p : E4) = c i t := fun p hp =>
    (Set.ext_iff.1 hcar p).1 ⟨p, hp, rfl⟩
  have hcone : S.carrier = L.cone r := by
    rw [hScar]
    ext z
    constructor
    · rintro ⟨i, t, ρ, hρ, rfl⟩
      obtain ⟨p, hp, e⟩ := hcurve (i := i) (t := t)
      exact ⟨p, hp, ρ, hρ, by rw [e]⟩
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      obtain ⟨i, t, e⟩ := hpoint p hp
      exact ⟨i, t, ρ, hρ, by rw [e]⟩
  have hnor : S.normal = L.coneFraming r := by
    rw [hSnor]
    ext z
    constructor
    · rintro ⟨i, t, ρ, hρ, rfl⟩
      obtain ⟨v, hv, e⟩ := (Set.ext_iff.1 hfra (c i t, N i t)).2 ⟨i, t, rfl⟩
      exact ⟨v, hv, ρ, hρ, (congrArg (fun w : E4 × E4 =>
        (⟨ρ • w.1, ρ • w.2⟩ : TangentBundle (𝓡 4) E4)) e).symm⟩
    · rintro ⟨v, hv, ρ, hρ, rfl⟩
      obtain ⟨i, t, e⟩ := (Set.ext_iff.1 hfra _).1 ⟨v, hv, rfl⟩
      exact ⟨i, t, ρ, hρ, congrArg (fun w : E4 × E4 =>
        (⟨ρ • w.1, ρ • w.2⟩ : TangentBundle (𝓡 4) E4)) e⟩
  have hmem : ∀ z ∈ S.carrier, ∃ p ∈ L.carrier, ∃ t ∈ Set.Icc r 1,
      z = t • (p : E4) ∧ ‖z‖ = t := by
    rw [hcone]
    rintro z ⟨p, hp, t, ht, rfl⟩
    exact ⟨p, hp, t, ht, rfl, by rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (h0.trans_le ht.1)]⟩
  have hin : S.carrier ∩ b.image = b.sphereMap '' L.carrier := by
    rw [hbs]
    ext z
    constructor
    · rintro ⟨hz, q, hq, rfl⟩
      obtain ⟨p, hp, t, ht, e, et⟩ := hmem _ hz
      rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at et
      have htr : t = r := le_antisymm
        (et ▸ mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 hq)) ht.1
      exact ⟨p, hp, by rw [e, htr]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hcone ▸ ⟨p, hp, r, ⟨le_rfl, h1.le⟩, rfl⟩,
        ⟨p, sphere_subset_closedBall p.2, hb _⟩⟩
  have hrange : S.carrier ∩ Set.range b.sphereMap = b.sphereMap '' L.carrier :=
    subset_antisymm
      ((Set.inter_subset_inter_right _ (by
        rintro _ ⟨q, rfl⟩; exact ⟨q, sphere_subset_closedBall q.2, rfl⟩)).trans_eq hin)
      (Set.subset_inter (hin ▸ Set.inter_subset_left) (Set.image_subset_range _ _))
  have hstd : Ball.standard.sphereMap = fun q : sphere (0 : E4) 1 => (q : E4) := rfl
  refine ⟨⟨fun _ => b, S, fun _ _ h => absurd rfl h, fun _ => hin, fun _ => ⟨hrange, ?_, ?_⟩,
    fun _ => ?_, fun z hz => ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨r, h0, h1, fun q _ => hb q, hcone, ?_⟩,
    fun q _ => hb q⟩
  · intro v hv
    obtain ⟨i, t, l, hl, ep, ev⟩ := htan v hv
    refine ⟨(v.proj : E4), by simp, ?_⟩
    have hd : HasFDerivAt b.toFun (r • ContinuousLinearMap.id ℝ E4) (c i t) := by
      rw [show b.toFun = fun q => r • q from funext hb]
      exact (hasFDerivAt_id (𝕜 := ℝ) (c i t)).const_smul r
    rw [hbs, Ring.tangentMap_smul_coe]
    change (_, (⟨r • (v.proj : E4), r • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ _
    rw [ev, ep, hd.hasMFDerivAt.mfderiv, hb]
    exact (hSfr i t l hl).2
  · rw [hbs, hnor]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, r, ⟨le_rfl, h1.le⟩, Ring.tangentMap_smul_coe r v⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    exact (mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 hq)).trans_lt h1
  · obtain ⟨p, -, t, ht, -, et⟩ := hmem z hz
    exact mem_closedBall_zero_iff.2 (et ▸ ht.2)
  · rw [hstd]
    ext z
    constructor
    · rintro ⟨hz, q, rfl⟩
      obtain ⟨p, hp, t, -, e, et⟩ := hmem _ hz
      rw [norm_eq_of_mem_sphere q] at et
      exact ⟨p, hp, by rw [e, ← et, one_smul]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hcone ▸ ⟨p, hp, 1, ⟨h1.le, le_rfl⟩, (one_smul ℝ _).symm⟩, p, rfl⟩
  · intro v hv
    obtain ⟨i, t, l, hl, ep, ev⟩ := htan v hv
    refine ⟨(v.proj : E4), by simp, ?_⟩
    rw [hstd, tangentMap_coe, show Ball.standard.toFun = id from rfl, mfderiv_id, ev, ep]
    exact (hSfr i t l hl).1
  · rw [hstd, hnor]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, 1, ⟨h1.le, le_rfl⟩, by rw [tangentMap_coe, one_smul, one_smul]⟩
  · rw [hSbd, Set.iUnion_const, hbs, hstd]
    ext z
    constructor
    · rintro ⟨i, t, h⟩
      obtain ⟨p, hp, e⟩ := hcurve (i := i) (t := t)
      rcases h with rfl | rfl
      · exact Or.inl ⟨p, hp, e⟩
      · exact Or.inr ⟨p, hp, congrArg (r • ·) e⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨i, t, e⟩ := hpoint p hp
        exact ⟨i, t, Or.inl e⟩
      · obtain ⟨i, t, e⟩ := hpoint p hp
        exact ⟨i, t, Or.inr (congrArg (r • ·) e)⟩
  · change S.normal = _
    rw [hnor]
    ext z
    simp only [SphereLink.coneFraming, Set.mem_ofPred_eq]
    refine exists_congr fun v => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => ?_
    rw [tangentMap_coe, tangentMap_smul]

end Lasagna.Diagram

end
