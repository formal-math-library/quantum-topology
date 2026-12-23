import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.FibreCoordinate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Calculus in the coordinates of a fibre atlas

The coordinates of a fibre atlas give a point of the bundle by a point of the surface and a
height. The height signed by the sense in which two tangent vectors of the surface turn in the
plane coordinates does not depend on the chosen coordinates, so heights over one point may be
averaged, and at a double point of a diagram the marked corners say which branch is higher.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace FibreAtlas

variable (A : FibreAtlas I J hM o p) {b b' x : F} {h : ℝ}

/-- The differential at `x` of the plane coordinates near `b`. -/
def coordDiff (b x : F) : E →L[ℝ] ℝ × ℝ :=
  differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I A.model b) x

/-- The cross product of two tangent vectors at `x` in the plane coordinates near `b`. -/
def coordCross (b x : F) (v w : E) : ℝ :=
  Link.planeCross (A.coordDiff b x v) (A.coordDiff b x w)

/-- The height near `b`, signed by the sense in which `v` turns towards `w` there. -/
def orientedHeight (b : F) (v w : E) (y : M) : ℝ :=
  (SignType.sign (A.coordCross b (p y) v w) : ℝ) * A.height b y

/-- The point over `x` whose height, signed by the sense of `v` and `w`, is `h`. -/
def orientedPoint (b x : F) (v w : E) (h : ℝ) : M :=
  A.point b x ((SignType.sign (A.coordCross b x v w) : ℝ) * h)

/-- The point that divides two points of one fibre in the ratio `u : 1 - u` of heights. -/
def between (u : ℝ) (y y' : M) : M :=
  A.point (p y) (p y) ((1 - u) * A.height (p y) y + u * A.height (p y) y')

/-- The height near `b` as a fibre coordinate. -/
def fibreCoordinate (b : F) : FibreCoordinate I J p :=
  ⟨A.base b, A.height b, A.point b, A.isOpen_base b, A.height_mem b, A.proj_point b,
    A.height_point b, A.point_height b, A.contMDiffOn_height b, A.contMDiffOn_point b⟩

/-- A nonzero vertical vector changes the height. -/
lemma differential_height_ne_zero {y : M} (hb : p y ∈ A.base b) {z : E'}
    (hz : differential J I p y z = 0) (hne : z ≠ 0) :
    differential J 𝓘(ℝ) (A.height b) y z ≠ 0 :=
  fun h => hne ((A.fibreCoordinate b).eq_zero_of_differential A.contMDiff_proj hb hz h)

/-- The height near `b` is smooth over the open set round `b`. -/
lemma contMDiffAt_height {y : M} (hy : p y ∈ A.base b) :
    ContMDiffAt J 𝓘(ℝ) ∞ (A.height b) y :=
  (A.contMDiffOn_height b).contMDiffAt
    (((A.isOpen_base b).preimage A.contMDiff_proj.continuous).mem_nhds hy)

/-- The point of given place and height depends smoothly on both. -/
lemma contMDiffAt_point (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => A.point b z.1 z.2) (x, h) :=
  (A.contMDiffOn_point b).contMDiffAt
    (((A.isOpen_base b).prod isOpen_Ioo).mem_nhds ⟨hx, hh⟩)

/-- The section of constant height is smooth. -/
lemma contMDiffAt_section (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt I J ∞ (fun z => A.point b z h) x :=
  (A.contMDiffAt_point hx hh).comp (f := fun z : F => (z, h)) x
    (contMDiffAt_id.prodMk contMDiffAt_const)

/-- A fibre is a smooth curve in the height. -/
lemma contMDiffAt_fibre (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ) J ∞ (fun s => A.point b x s) h :=
  (A.contMDiffAt_point hx hh).comp (f := fun s : ℝ => (x, s)) h
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The lift of a tangent vector along the section of height `h`. -/
def lift (b x : F) (h : ℝ) (v : E) : E' := differential I J (fun z => A.point b z h) x v

/-- The vertical vector of unit speed in the height near `b`. -/
def vertical (b x : F) (h : ℝ) : E' :=
  differential 𝓘(ℝ) J (fun s => A.point b x s) h 1

/-- A lift projects to the vector lifted. -/
lemma proj_lift (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) (v : E) :
    differential J I p (A.point b x h) (A.lift b x h v) = v := by
  have hev : (p ∘ fun z => A.point b z h) =ᶠ[𝓝 x] id :=
    ((A.isOpen_base b).eventually_mem hx).mono fun z hz => A.proj_point b z hz h hh
  have hc := mfderiv_comp (I := I) (I' := J) (I'' := I) x
    ((A.contMDiff_proj.mdifferentiable (by simp)) _)
    ((A.contMDiffAt_section hx hh).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The vertical vector projects to zero. -/
lemma proj_vertical (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    differential J I p (A.point b x h) (A.vertical b x h) = 0 := by
  have hev : (p ∘ fun s => A.point b x s) =ᶠ[𝓝 h] fun _ => x :=
    (isOpen_Ioo.eventually_mem hh).mono fun s hs => A.proj_point b x hx s hs
  have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := I) h
    ((A.contMDiff_proj.mdifferentiable (by simp)) _)
    ((A.contMDiffAt_fibre hx hh).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_const] at hc
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm

/-- A function of a point near one of given height changes along the vertical vector as it does
along the fibre. -/
lemma differential_vertical {f : M → ℝ} {g : ℝ → ℝ} {c : ℝ} (hx : x ∈ A.base b)
    (hh : h ∈ Ioo (-1 : ℝ) 1) (hf : ContMDiffAt J 𝓘(ℝ) ∞ f (A.point b x h))
    (hev : (f ∘ fun s => A.point b x s) =ᶠ[𝓝 h] g) (hg : HasDerivAt g c h) :
    differential J 𝓘(ℝ) f (A.point b x h) (A.vertical b x h) = c := by
  have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := 𝓘(ℝ)) h (hf.mdifferentiableAt (by simp))
    ((A.contMDiffAt_fibre hx hh).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hc
  refine Eq.trans ?_ (hg.deriv ▸ (fderiv_apply_one_eq_deriv : fderiv ℝ g h 1 = deriv g h))
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm

/-- The vertical vector raises the height at unit speed. -/
lemma height_vertical (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    differential J 𝓘(ℝ) (A.height b) (A.point b x h) (A.vertical b x h) = 1 :=
  A.differential_vertical hx hh (A.contMDiffAt_height (by rwa [A.proj_point b x hx h hh]))
    ((isOpen_Ioo.eventually_mem hh).mono fun s hs => A.height_point b x hx s hs) (hasDerivAt_id h)

/-- Lifts of two vectors and a vertical vector are positively oriented according to the cross
product below and the change of height above. -/
lemma isPositiveFrame_lift (hx : x ∈ A.base b) (hh : h ∈ Ioo (-1 : ℝ) 1) (v w : E) (c : ℝ) :
    IsPositiveFrame (o.orient (A.point b x h))
      (fun k => ![A.lift b x h v, A.lift b x h w, c • A.vertical b x h] (Fin.cast hM k)) ↔
      0 < A.coordCross b x v w * c := by
  refine (A.positive b _ (by rwa [A.proj_point b x hx h hh]) _ _ _
    (by rw [map_smul, A.proj_vertical hx hh, smul_zero])).trans ?_
  rw [A.proj_lift hx hh, A.proj_lift hx hh, map_smul, A.height_vertical hx hh,
    A.proj_point b x hx h hh]
  simp [coordCross, coordDiff]

variable [IsManifold I ∞ F]

/-- The differential of the plane coordinates is injective. -/
lemma injective_coordDiff (hx : x ∈ A.base b) : Function.Injective (A.coordDiff b x) := by
  have he := A.base_subset b hx
  have h₁ : mfderiv I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I A.model b) x =
      (A.model : E →L[ℝ] ℝ × ℝ).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I b) x) := by
    rw [show surfaceCoord I A.model b = (A.model : E →L[ℝ] ℝ × ℝ) ∘ extChartAt I b from rfl,
      mfderiv_comp x (A.model : E →L[ℝ] ℝ × ℝ).mdifferentiableAt
        (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])),
      (A.model : E →L[ℝ] ℝ × ℝ).mfderiv_eq]
    rfl
  intro v w hvw
  rw [coordDiff, differential, h₁] at hvw
  exact (isInvertible_mfderiv_extChartAt (I := I) he).injective (A.model.injective hvw)

/-- The differential of the plane coordinates is surjective. -/
lemma surjective_coordDiff (hx : x ∈ A.base b) : Function.Surjective (A.coordDiff b x) := by
  have : FiniteDimensional ℝ E := A.model.symm.toLinearEquiv.finiteDimensional
  have hd : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) := A.model.toLinearEquiv.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1
    (A.injective_coordDiff hx)

/-- Over every point there are two vectors that turn positively in given coordinates. -/
lemma exists_coordCross_eq_one (hx : x ∈ A.base b) : ∃ v w, A.coordCross b x v w = 1 := by
  obtain ⟨v, hv⟩ := A.surjective_coordDiff hx (1, 0)
  obtain ⟨w, hw⟩ := A.surjective_coordDiff hx (0, 1)
  exact ⟨v, w, by simp [coordCross, hv, hw, Link.planeCross]⟩

/-- The cross product in coordinates vanishes exactly on dependent pairs. -/
lemma coordCross_eq_zero_iff (hx : x ∈ A.base b) (v w : E) :
    A.coordCross b x v w = 0 ↔ ¬LinearIndependent ℝ ![v, w] := by
  have hmap : LinearIndependent ℝ ![A.coordDiff b x v, A.coordDiff b x w] ↔
      LinearIndependent ℝ ![v, w] := by
    rw [← LinearMap.linearIndependent_iff (v := ![v, w]) (A.coordDiff b x).toLinearMap
      (LinearMap.ker_eq_bot.2 (A.injective_coordDiff hx))]
    congr! 1
    funext k
    fin_cases k <;> rfl
  rw [← hmap, coordCross, LinearIndependent.pair_iff]
  generalize A.coordDiff b x v = a, A.coordDiff b x w = c
  constructor
  · intro h0 hli
    simp only [Link.planeCross] at h0
    obtain ⟨h₁, h₂⟩ := hli c.2 (-a.2) (Prod.ext (by simp; linarith) (by simp; ring))
    obtain ⟨h₃, h₄⟩ := hli c.1 (-a.1) (Prod.ext (by simp; ring) (by simp; linarith))
    rw [neg_eq_zero] at h₂ h₄
    obtain ⟨h₅, -⟩ := hli 1 0 (Prod.ext (by simp [h₄]) (by simp [h₂]))
    exact one_ne_zero h₅
  · intro hli
    by_contra h0
    refine hli fun s t hst => ?_
    have e₁ := congrArg Prod.fst hst
    have e₂ := congrArg Prod.snd hst
    simp only [Link.planeCross] at h0
    simp at e₁ e₂
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right h0
      linear_combination c.2 * e₁ - c.1 * e₂
    · refine (mul_eq_zero.1 ?_).resolve_right h0
      linear_combination a.1 * e₂ - a.2 * e₁

/-- The height signed by the sense of two vectors does not depend on the coordinates. -/
theorem orientedHeight_eq {y : M} (hb : p y ∈ A.base b) (hb' : p y ∈ A.base b') (v w : E) :
    A.orientedHeight b' v w y = A.orientedHeight b v w y := by
  set x := p y with hxy
  rcases eq_or_ne (A.height b y) 0 with h0 | h0
  · have h0' : A.height b' y = 0 := by
      rcases A.height_compat b b' y hb hb' with e | e <;> simp [e, h0]
    simp [orientedHeight, h0, h0']
  by_cases hvw : LinearIndependent ℝ ![v, w]
  swap
  · simp [orientedHeight, ← hxy, (A.coordCross_eq_zero_iff hb v w).2 hvw,
      (A.coordCross_eq_zero_iff hb' v w).2 hvw]
  set h := A.height b y with hh_def
  have hh := A.height_mem b y hb
  have hy : A.point b x h = y := A.point_height b y hb
  -- along the fibre the sign between the two heights is constant near `y`
  obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ A.height b' y = ε * h := by
    rcases A.height_compat b b' y hb hb' with e | e
    exacts [⟨1, Or.inl rfl, by simp [e, ← hh_def]⟩, ⟨-1, Or.inr rfl, by simp [e, ← hh_def]⟩]
  have hsm : ContMDiffAt J 𝓘(ℝ) ∞ (A.height b') (A.point b x h) :=
    hy.symm ▸ A.contMDiffAt_height hb'
  have hev : (A.height b' ∘ fun s => A.point b x s) =ᶠ[𝓝 h] fun s => ε * s := by
    have hc : ContinuousAt (fun s => A.height b' (A.point b x s)) h :=
      hsm.continuousAt.comp (f := fun s => A.point b x s) (A.contMDiffAt_fibre hb hh).continuousAt
    have hne : ∀ᶠ s in 𝓝 h, A.height b' (A.point b x s) + ε * s ≠ 0 := by
      refine (hc.add (continuousAt_const.mul continuousAt_id)).eventually_ne ?_
      simp only [hy, hεy, Pi.add_apply, Pi.mul_apply, id_eq]
      rcases hε with rfl | rfl <;> intro h' <;> exact h0 (by linarith)
    filter_upwards [isOpen_Ioo.eventually_mem hh, hne] with s hs hs'
    have hp := A.proj_point b x hb s hs
    have hcs := A.height_compat b b' (A.point b x s) (by rwa [hp]) (by rwa [hp])
    rw [A.height_point b x hb s hs] at hcs
    simp only [Function.comp_apply]
    rcases hcs with e | e <;> rcases hε with rfl | rfl <;>
      first
        | linarith
        | exact absurd (by linarith) hs'
  have hd : differential J 𝓘(ℝ) (A.height b') y (A.vertical b x h) = ε := by
    have := A.differential_vertical hb hh hsm hev (by simpa using (hasDerivAt_id h).const_mul ε)
    rwa [hy] at this
  have h₁ := A.isPositiveFrame_lift hb hh v w 1
  rw [one_smul, mul_one] at h₁
  have hzero : differential J I p y (A.vertical b x h) = 0 := hy ▸ A.proj_vertical hb hh
  have h₂ := A.positive b' y hb' (A.lift b x h v) (A.lift b x h w) (A.vertical b x h) hzero
  rw [show differential J I p y (A.lift b x h v) = v from hy ▸ A.proj_lift hb hh v,
    show differential J I p y (A.lift b x h w) = w from hy ▸ A.proj_lift hb hh w, hd] at h₂
  have hiff : 0 < A.coordCross b x v w ↔ 0 < A.coordCross b' x v w * ε :=
    h₁.symm.trans (hy.symm ▸ h₂)
  have n₁ : A.coordCross b x v w ≠ 0 := fun e => (A.coordCross_eq_zero_iff hb v w).1 e hvw
  have n₂ : A.coordCross b' x v w ≠ 0 := fun e => (A.coordCross_eq_zero_iff hb' v w).1 e hvw
  simp only [orientedHeight, ← hxy, hεy]
  rcases lt_or_gt_of_ne n₁ with c₁ | c₁ <;> rcases lt_or_gt_of_ne n₂ with c₂ | c₂ <;>
    rcases hε with rfl | rfl <;>
    simp only [sign_neg, sign_pos, c₁, c₂, SignType.coe_one, SignType.coe_neg_one,
      ← hh_def] <;>
    first
      | ring1
      | (exfalso; linarith [hiff.1 c₁])
      | (exfalso; linarith [hiff.2 (by linarith)])

/-- Over each point the heights of two coordinates differ by one sign. -/
lemma exists_height_sign (hb : x ∈ A.base b) (hb' : x ∈ A.base b') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y, p y = x → A.height b' y = ε * A.height b y := by
  obtain ⟨v, w, h⟩ := A.exists_coordCross_eq_one hb
  have hne : A.coordCross b' x v w ≠ 0 := fun e =>
    (A.coordCross_eq_zero_iff hb' v w).1 e (by_contra fun hli => by
      simp [(A.coordCross_eq_zero_iff hb v w).2 hli] at h)
  have key : ∀ y, p y = x → (SignType.sign (A.coordCross b' x v w) : ℝ) * A.height b' y =
      A.height b y := fun y hy => by
    have := A.orientedHeight_eq (b := b) (b' := b') (hy ▸ hb) (hy ▸ hb') v w
    simpa [orientedHeight, hy, h] using this
  rcases lt_or_gt_of_ne hne with hc | hc <;> simp [hc] at key
  · exact ⟨-1, Or.inr rfl, fun y hy => by linarith [key y hy]⟩
  · exact ⟨1, Or.inl rfl, fun y hy => by linarith [key y hy]⟩

/-- Signed heights of a point read in one base are those read in another. -/
lemma orientedPoint_eq (hb : x ∈ A.base b) (hb' : x ∈ A.base b') {v w : E}
    (hvw : LinearIndependent ℝ ![v, w]) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    A.orientedPoint b' x v w h = A.orientedPoint b x v w h := by
  have hn : ∀ {c}, x ∈ A.base c → ((SignType.sign (A.coordCross c x v w) : ℝ) = 1 ∨
      (SignType.sign (A.coordCross c x v w) : ℝ) = -1) := fun {c} hc => by
    rcases lt_or_gt_of_ne fun e => (A.coordCross_eq_zero_iff hc v w).1 e hvw with e | e <;>
      simp [e]
  have hm : ∀ {c}, x ∈ A.base c →
      (SignType.sign (A.coordCross c x v w) : ℝ) * h ∈ Ioo (-1 : ℝ) 1 := fun {c} hc => by
    rcases hn hc with e | e <;> rw [e] <;> constructor <;> linarith [hh.1, hh.2]
  set y := A.orientedPoint b x v w h with hy
  have hp : p y = x := A.proj_point b x hb _ (hm hb)
  have hor : A.orientedHeight b v w y = h := by
    rw [orientedHeight, hp]
    simp only [hy, orientedPoint, A.height_point b x hb _ (hm hb)]
    rcases hn hb with e | e <;> rw [e] <;> ring
  have hor' := (A.orientedHeight_eq (hp ▸ hb) (hp ▸ hb') v w).trans hor
  rw [orientedHeight, hp] at hor'
  have hback : A.height b' y = (SignType.sign (A.coordCross b' x v w) : ℝ) * h := by
    rcases hn hb' with e | e <;> rw [e] at hor' ⊢ <;> linarith
  have := A.point_height b' y (hp ▸ hb')
  rwa [hp, hback] at this

/-- An average of two admissible heights is admissible. -/
lemma weighted_mem_Ioo {u s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (1 - u) * s + u * t ∈ Ioo (-1 : ℝ) 1 := by
  simpa using (convex_Ioo (-1 : ℝ) 1) hs ht (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)

/-- Heights may be averaged in any coordinates round the point. -/
lemma between_eq {y y' : M} {u : ℝ} (hb : p y ∈ A.base b) (hy : p y' = p y)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    A.between u y y' = A.point b (p y) ((1 - u) * A.height b y + u * A.height b y') := by
  have hself := A.mem_base (p y)
  obtain ⟨ε, -, hεh⟩ := A.exists_height_sign (b := b) (b' := p y) hb hself
  set t := (1 - u) * A.height b y + u * A.height b y'
  have ht : t ∈ Ioo (-1 : ℝ) 1 :=
    weighted_mem_Ioo hu (A.height_mem b y hb) (A.height_mem b y' (hy ▸ hb))
  have hp := A.proj_point b (p y) hb t ht
  have h₁ := A.point_height (p y) (A.point b (p y) t) (by rwa [hp])
  rw [hp, hεh _ hp, A.height_point b (p y) hb t ht] at h₁
  rw [between, hεh y rfl, hεh y' hy]
  refine Eq.trans ?_ h₁
  congr 1
  simp only [t]
  ring

omit [IsManifold I ∞ F] in
/-- An average lies over the point under the two points averaged. -/
lemma proj_between {y y' : M} {u : ℝ} (hy : p y' = p y) (hu : u ∈ Icc (0 : ℝ) 1) :
    p (A.between u y y') = p y :=
  A.proj_point _ _ (A.mem_base _) _ (weighted_mem_Ioo hu (A.height_mem _ y (A.mem_base _))
    (A.height_mem _ y' (hy ▸ A.mem_base _)))

/-- The height of an average is the average of the heights. -/
lemma height_between {y y' : M} {u : ℝ} (hb : p y ∈ A.base b) (hy : p y' = p y)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    A.height b (A.between u y y') = (1 - u) * A.height b y + u * A.height b y' := by
  rw [A.between_eq hb hy hu, A.height_point b _ hb]
  exact weighted_mem_Ioo hu (A.height_mem b y hb) (A.height_mem b y' (hy ▸ hb))

omit [IsManifold I ∞ F] in
/-- The average of weight zero is the first point. -/
@[simp] lemma between_zero (y y' : M) : A.between 0 y y' = y := by
  simp [between, A.point_height (p y) y (A.mem_base _)]

omit [IsManifold I ∞ F] in
/-- The average of weight one is the second point. -/
lemma between_one {y y' : M} (hy : p y' = p y) : A.between 1 y y' = y' := by
  have := A.point_height (p y) y' (hy ▸ A.mem_base _)
  rw [hy] at this
  simp [between, this]

/-- The average of two smooth families over one family of points is smooth. -/
lemma contMDiffAt_between {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
    [TopologicalSpace HN] {K : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] {f g : N → M} {u : N → ℝ} {q : N} (hf : ContMDiffAt K J ∞ f q)
    (hg : ContMDiffAt K J ∞ g q) (hu : ContMDiffAt K 𝓘(ℝ) ∞ u q)
    (hfg : ∀ z, p (g z) = p (f z)) (hmem : ∀ z, u z ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt K J ∞ (fun z => A.between (u z) (f z) (g z)) q := by
  set b := p (f q)
  have hb : p (f q) ∈ A.base b := A.mem_base _
  have hpf : ContMDiffAt K I ∞ (fun z => p (f z)) q := (A.contMDiff_proj _).comp q hf
  have hev : (fun z => A.between (u z) (f z) (g z)) =ᶠ[𝓝 q]
      fun z => A.point b (p (f z)) ((1 - u z) * A.height b (f z) + u z * A.height b (g z)) := by
    filter_upwards [hpf.continuousAt.preimage_mem_nhds ((A.isOpen_base b).mem_nhds hb)] with z hz
    exact A.between_eq hz (hfg z) (hmem z)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have h₁ : ContMDiffAt K 𝓘(ℝ) ∞ (fun z => A.height b (f z)) q :=
    (A.contMDiffAt_height hb).comp q hf
  have h₂ : ContMDiffAt K 𝓘(ℝ) ∞ (fun z => A.height b (g z)) q :=
    (A.contMDiffAt_height (by rwa [hfg])).comp q hg
  refine (A.contMDiffAt_point hb (weighted_mem_Ioo (hmem q) (A.height_mem b _ hb)
    (A.height_mem b _ (by rwa [hfg])))).comp
      (f := fun z => (p (f z), (1 - u z) * A.height b (f z) + u z * A.height b (g z))) q
      (hpf.prodMk ?_)
  exact (show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (1 - z.1) * z.2.1 + z.1 * z.2.2 by
    fun_prop).contDiffAt.comp_contMDiffAt (hu.prodMk_space (h₁.prodMk_space h₂))

/-- The velocity of a curve in plane coordinates. -/
lemma coordDiff_velocity {γ : ℝ → F} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hb : γ t ∈ A.base b) :
    A.coordDiff b (γ t) (curveVelocity I γ t) =
      deriv (fun s => surfaceCoord I A.model b (γ s)) t := by
  have hs : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I A.model b) (γ t) :=
    (A.model : E →L[ℝ] ℝ × ℝ).mdifferentiableAt.comp (γ t)
      (mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact A.base_subset b hb))
  have hc := mfderiv_comp t hs hγ
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm.trans
    ((congrArg (fun l : ℝ →L[ℝ] ℝ × ℝ => l 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv)

end FibreAtlas

namespace MarkedDiagram

variable [IsManifold I ∞ F] [T2Space F] {A : FibreAtlas I J hM o p} {D : MarkedDiagram I F}
  {L : BandLink J M}
  {e : Fin D.numComponents ≃ Fin L.numComponents}

/-- At a double point the two branches of a realisation have different heights. -/
lemma IsRealisation.height_ne (h : D.IsRealisation hM o p L e) {a c : Fin D.numComponents × ℝ}
    (hd : D.IsDouble a c) {b : F} (hb : D.curve a.1 a.2 ∈ A.base b) :
    A.height b (L.curve (e a.1) a.2) ≠ A.height b (L.curve (e c.1) c.2) := fun he => by
  have hc : p (L.curve (e c.1) c.2) = D.curve a.1 a.2 := (h.1 _ _).trans hd.1.symm
  have ha := h.1 a.1 a.2
  have h₁ := A.point_height b _ (ha.symm ▸ hb)
  have h₂ := A.point_height b _ (hc.symm ▸ hb)
  rw [ha, he] at h₁
  rw [hc] at h₂
  obtain ⟨hi, hk⟩ := L.isBandFamily.injective _ _ _ _ (h₁.symm.trans h₂)
  exact hd.2 ⟨e.injective hi, hk⟩

/-- At a double point of a realisation the marked corner is the one swept positively from the
higher branch. -/
theorem IsRealisation.isMarked_iff (h : D.IsRealisation hM o p L e)
    {a c : Fin D.numComponents × ℝ} (hd : D.IsDouble a c) {b : F}
    (hb : D.curve a.1 a.2 ∈ A.base b) :
    D.IsMarked a c ↔ 0 < A.coordCross b (D.curve a.1 a.2) (curveVelocity I (D.curve a.1) a.2)
        (curveVelocity I (D.curve c.1) c.2) *
      (A.height b (L.curve (e a.1) a.2) - A.height b (L.curve (e c.1) c.2)) := by
  set x := D.curve a.1 a.2 with hx
  set ha := A.height b (L.curve (e a.1) a.2) with hha
  set hc := A.height b (L.curve (e c.1) c.2) with hhc
  have pa : p (L.curve (e a.1) a.2) = x := h.1 _ _
  have pc : p (L.curve (e c.1) c.2) = x := (h.1 _ _).trans hd.1.symm
  have hne : ha ≠ hc := h.height_ne hd hb
  -- the height along the path from the branch `c` to the branch `a`
  set g : ℝ → ℝ := fun s =>
    (1 - (1 - Real.cos (Real.pi * s)) / 2) * hc + (1 - Real.cos (Real.pi * s)) / 2 * ha with hg
  have hgm : ∀ s, g s ∈ Ioo (-1 : ℝ) 1 := fun s =>
    FibreAtlas.weighted_mem_Ioo ⟨by linarith [Real.cos_le_one (Real.pi * s)],
      by linarith [Real.neg_one_le_cos (Real.pi * s)]⟩ (A.height_mem b _ (pc ▸ hb))
      (A.height_mem b _ (pa ▸ hb))
  have hgd : ∀ s, HasDerivAt g (Real.pi * Real.sin (Real.pi * s) / 2 * (ha - hc)) s := fun s => by
    have h₁ : HasDerivAt (fun u => (1 - Real.cos (Real.pi * u)) / 2)
        (Real.pi * Real.sin (Real.pi * s) / 2) s :=
      ((((hasDerivAt_id s).const_mul Real.pi).cos.const_sub 1).div_const 2).congr_deriv
        (by simp only [id]; ring)
    exact (((h₁.const_sub 1).mul_const hc).add (h₁.mul_const ha)).congr_deriv (by ring)
  set γ : ℝ → M := fun s => A.point b x (g s) with hγdef
  have hγs : ContMDiff 𝓘(ℝ) J ∞ γ := fun s => by
    refine (A.contMDiffAt_fibre hb (hgm s)).comp (f := g) s (contMDiffAt_iff_contDiffAt.2 ?_)
    simp only [hg]
    fun_prop
  have hγp : ∀ s, p (γ s) = x := fun s => A.proj_point b x hb _ (hgm s)
  have hvel : ∀ s, (curveVelocity J γ s : E') =
      (Real.pi * Real.sin (Real.pi * s) / 2 * (ha - hc)) • A.vertical b x (g s) := fun s => by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := J) (f := g)
      (g := fun u => A.point b x u) s ((A.contMDiffAt_fibre hb (hgm s)).mdifferentiableAt (by simp))
      (hgd s).differentiableAt.mdifferentiableAt
    refine (DFunLike.congr_fun hcomp (1 : ℝ)).trans ?_
    have h1 : differential 𝓘(ℝ) 𝓘(ℝ) g s 1 = Real.pi * Real.sin (Real.pi * s) / 2 * (ha - hc) :=
      (congrArg (fun l : ℝ →L[ℝ] ℝ => l 1) mfderiv_eq_fderiv).trans
        (fderiv_apply_one_eq_deriv.trans (hgd s).deriv)
    refine (congrArg (mfderiv 𝓘(ℝ) J (fun u => A.point b x u) (g s)) h1).trans ?_
    exact ((congrArg _ (mul_one _).symm).trans (map_smul
      (differential 𝓘(ℝ) J (fun u => A.point b x u) (g s)) _ (1 : ℝ)))
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < Real.pi * Real.sin (Real.pi * s) / 2 := fun s hs => by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
      (by nlinarith [Real.pi_pos, hs.2])
    positivity
  have hvne : ∀ s ∈ Ioo (0 : ℝ) 1, curveVelocity J γ s ≠ 0 := fun s hs h0 => by
    have h1 : differential J 𝓘(ℝ) (A.height b) (γ s) (curveVelocity J γ s : E') = 0 :=
      (congrArg _ h0).trans (map_zero _)
    rw [hvel s, map_smul, A.height_vertical hb (hgm s), smul_eq_mul, mul_one] at h1
    exact mul_ne_zero (hpos s hs).ne' (sub_ne_zero.2 hne) h1
  have e₀ : γ 0 = L.curve (e c.1) c.2 := by
    have := A.point_height b _ (pc.symm ▸ hb)
    rw [pc] at this
    simp [hγdef, hg, hhc, this]
  have e₁ : γ 1 = L.curve (e a.1) a.2 := by
    have := A.point_height b _ (pa.symm ▸ hb)
    rw [pa] at this
    simp [hγdef, hg, hha, this]
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [h.2.2 a c hd γ hγs hγp hvne e₀ e₁ _ hhalf _ _ (A.proj_lift hb (hgm _) _)
    (A.proj_lift hb (hgm _) _), hvel,
    show o.orient (γ (1 / 2)) = o.orient (A.point b x (g (1 / 2))) from rfl]
  refine (A.isPositiveFrame_lift hb (hgm (1 / 2)) _ _ _).trans ?_
  have hp := hpos _ hhalf
  constructor <;> intro hh
  · refine pos_of_mul_pos_right (a := Real.pi * Real.sin (Real.pi * (1 / 2)) / 2) ?_ hp.le
    linarith
  · have := mul_pos hp hh
    linarith

end MarkedDiagram

end Canon
