/-
Horizontal shears of the box of a tangle: the maps `(x, y, z) ↦ (χ (x, z), y, z)` that move the
points of each level along the `x`-axis.
-/
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.Product

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- `IsXShear χ w`: the map `(x, y, z) ↦ (χ (x, z), y, z)` is a horizontal shear of the boxes of
width `w`.  The function `χ` is smooth, and at every height `z` the map `x ↦ χ (x, z)` is an
increasing diffeomorphism of the line that fixes `0` and `w`. -/
structure IsXShear (χ : ℝ × ℝ → ℝ) (w : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  isIncrDiffeo : ∀ z, IsIncrDiffeo fun x => χ (x, z)
  apply_zero : ∀ z, χ (0, z) = 0
  apply_width : ∀ z, χ (w, z) = w

/-- The horizontal shear `(x, y, z) ↦ (χ (x, z), y, z)`. -/
def xShearMap (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (χ (p.1, p.2.2), p.2.1, p.2.2)

/-- The image of the vector `v` at the point `p` under the differential of the horizontal shear
`(x, y, z) ↦ (χ (x, z), y, z)`. -/
noncomputable def xShearVec (χ : ℝ × ℝ → ℝ) (p v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2), v.2.1, v.2.2)

/-- The differential of a horizontal shear commutes with the multiplication by a number. -/
theorem xShearVec_smul (χ : ℝ × ℝ → ℝ) (p v : ℝ × ℝ × ℝ) (k : ℝ) :
    xShearVec χ p (k • v) = k • xShearVec χ p v := by
  have h : ((k • v).1, (k • v).2.2) = k • (v.1, v.2.2) := rfl
  unfold xShearVec
  rw [h, map_smul]
  rfl

/-- The differential of a horizontal shear is additive. -/
theorem xShearVec_sub (χ : ℝ × ℝ → ℝ) (p v v' : ℝ × ℝ × ℝ) :
    xShearVec χ p (v - v') = xShearVec χ p v - xShearVec χ p v' := by
  have h : ((v - v').1, (v - v').2.2) = (v.1, v.2.2) - (v'.1, v'.2.2) := rfl
  unfold xShearVec
  rw [h, map_sub]
  rfl

/-- The differential of a horizontal shear fixes the vector `(0, -1, 0)`. -/
theorem xShearVec_zero_neg_one_zero (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    xShearVec χ p (0, -1, 0) = (0, -1, 0) := by
  refine Prod.ext ?_ rfl
  show fderiv ℝ χ (p.1, p.2.2) ((0 : ℝ), (0 : ℝ)) = 0
  exact map_zero _

/-- The differential of the identity, seen as the horizontal shear given by the first
coordinate, is the identity. -/
theorem xShearVec_fst (p v : ℝ × ℝ × ℝ) : xShearVec Prod.fst p v = v := by
  refine Prod.ext ?_ rfl
  show fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (p.1, p.2.2) (v.1, v.2.2) = v.1
  rw [fderiv_fst]
  rfl

/-- The differential of the horizontal shear `(x, y, z) ↦ (f x, y, z)` given by a function of
the `x`-coordinate alone. -/
theorem xShearVec_comp_fst {f : ℝ → ℝ} (p v : ℝ × ℝ × ℝ) (hf : DifferentiableAt ℝ f p.1) :
    xShearVec (fun q : ℝ × ℝ => f q.1) p v = (deriv f p.1 * v.1, v.2.1, v.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => f q.1)
      (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) (p.1, p.2.2) :=
    hf.hasDerivAt.comp_hasFDerivAt (p.1, p.2.2) hasFDerivAt_fst
  refine Prod.ext ?_ rfl
  show fderiv ℝ (fun q : ℝ × ℝ => f q.1) (p.1, p.2.2) (v.1, v.2.2) = deriv f p.1 * v.1
  rw [h1.fderiv]
  rfl

/-- A smooth field of vectors along a smooth map stays smooth when pushed forward by the
differentials of the members of a smooth family of horizontal shears. -/
theorem contDiff_xShearVec_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ × ℝ → ℝ} (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2) {ρ : E → ℝ}
    {γ ν : E → ℝ × ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun q => xShearVec (X (ρ q)) (γ q) (ν q) := by
  have key : ∀ (s : ℝ) (x w : ℝ × ℝ), fderiv ℝ (X s) x w =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => X q.1 q.2) (s, x) (0, w) := by
    intro s x w
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => (s, y)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x :=
      hasFDerivAt_prodMk_right s x
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => X q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => X q.1 q.2) (s, x)) (s, x) :=
      ((hX.differentiable (by simp)) _).hasFDerivAt
    have h3 : fderiv ℝ (X s) x = (fderiv ℝ (fun q : ℝ × ℝ × ℝ => X q.1 q.2) (s, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := (h2.comp x h1).fderiv
    rw [h3]
    rfl
  have e : (fun q => xShearVec (X (ρ q)) (γ q) (ν q)) = fun q =>
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => X q.1 q.2) (ρ q, ((γ q).1, (γ q).2.2))
        (0, ((ν q).1, (ν q).2.2)), (ν q).2.1, (ν q).2.2) :=
    funext fun q => Prod.ext (key _ _ _) rfl
  rw [e]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun q : ℝ × ℝ × ℝ => X q.1 q.2) := hX.fderiv_right (by simp)
  exact ((h1.comp (hρ.prodMk (hγ.fst.prodMk hγ.snd.snd))).clm_apply
    (contDiff_const.prodMk (hν.fst.prodMk hν.snd.snd))).prodMk (hν.snd.fst.prodMk hν.snd.snd)

/-- A smooth field of vectors along a smooth map stays smooth when pushed forward by the
differential of a horizontal shear. -/
theorem contDiff_xShearVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {γ ν : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) : ContDiff ℝ ∞ fun q => xShearVec χ (γ q) (ν q) :=
  contDiff_xShearVec_family (X := fun _ => χ) (hχ.comp contDiff_snd)
    (contDiff_const (c := (0 : ℝ))) hγ hν

/-- The derivative of a curve composed with a horizontal shear. -/
theorem hasDerivAt_xShearMap {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun t => xShearMap χ (γ t)) (xShearVec χ (γ t) v) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t => (γ t).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h21 : HasDerivAt (fun t => (γ t).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h22 : HasDerivAt (fun t => (γ t).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h3 : HasFDerivAt χ (fderiv ℝ χ ((γ t).1, (γ t).2.2)) ((γ t).1, (γ t).2.2) :=
    ((hχ.differentiable (by simp)) _).hasFDerivAt
  exact (h3.comp_hasDerivAt t (h1.prodMk h22)).prodMk (h21.prodMk h22)

/-- The derivative of a smooth function of `(x, z)` in the direction of the `x`-axis. -/
theorem fderiv_apply_fst_zero {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x z u : ℝ) :
    fderiv ℝ χ (x, z) (u, 0) = u * deriv (fun x => χ (x, z)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x, z)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
  have h3 : HasFDerivAt χ (fderiv ℝ χ (x, z)) (x, z) :=
    ((hχ.differentiable (by simp)) _).hasFDerivAt
  have h2 : deriv (fun x => χ (x, z)) x = fderiv ℝ χ (x, z) ((1 : ℝ), (0 : ℝ)) :=
    (h3.comp_hasDerivAt x h1).deriv
  have h : ((u, 0) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [h2, h, map_smul, smul_eq_mul]

/-- The differential of a horizontal shear is injective. -/
theorem IsXShear.xShearVec_eq_zero {χ : ℝ × ℝ → ℝ} {w : ℝ} (h : IsXShear χ w) {p v : ℝ × ℝ × ℝ}
    (hv : xShearVec χ p v = 0) : v = 0 := by
  have e1 : fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2) = 0 := congrArg Prod.fst hv
  have e2 : v.2.1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hv
  have e3 : v.2.2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hv
  rw [e3, fderiv_apply_fst_zero h.contDiff, mul_eq_zero] at e1
  exact Prod.ext (e1.resolve_right ((h.isIncrDiffeo _).deriv_pos _).ne') (Prod.ext e2 e3)

/-- A horizontal shear is injective. -/
theorem IsXShear.xShearMap_injective {χ : ℝ × ℝ → ℝ} {w : ℝ} (h : IsXShear χ w) :
    Function.Injective (xShearMap χ) := by
  intro p q hpq
  have e1 : χ (p.1, p.2.2) = χ (q.1, q.2.2) := congrArg Prod.fst hpq
  have e2 : (xShearMap χ p).2.1 = (xShearMap χ q).2.1 := by rw [hpq]
  have e3 : (xShearMap χ p).2.2 = (xShearMap χ q).2.2 := by rw [hpq]
  change p.2.1 = q.2.1 at e2
  change p.2.2 = q.2.2 at e3
  rw [e3] at e1
  exact Prod.ext ((h.isIncrDiffeo _).strictMono.injective e1) (Prod.ext e2 e3)

/-- A horizontal shear of the boxes of width `w` maps the open box into itself. -/
theorem IsXShear.xShearMap_mem_openBox {χ : ℝ × ℝ → ℝ} {w : ℝ} (h : IsXShear χ w) {H : ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w H) : xShearMap χ p ∈ openBox w H := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show 0 < χ (p.1, p.2.2)
    rw [← h.apply_zero p.2.2]
    exact (h.isIncrDiffeo _).strictMono h1
  · show χ (p.1, p.2.2) < w
    rw [← h.apply_width p.2.2]
    exact (h.isIncrDiffeo _).strictMono h2

/-- A horizontal shear of the boxes of width `w` maps the end lines into themselves. -/
theorem IsXShear.xShearMap_mem_endLines {χ : ℝ × ℝ → ℝ} {w : ℝ} (h : IsXShear χ w) {H : ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w H) : xShearMap χ p ∈ endLines w H := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨?_, ?_, h3, h4⟩
  · show 0 < χ (p.1, p.2.2)
    rw [← h.apply_zero p.2.2]
    exact (h.isIncrDiffeo _).strictMono h1
  · show χ (p.1, p.2.2) < w
    rw [← h.apply_width p.2.2]
    exact (h.isIncrDiffeo _).strictMono h2

/-- Composition with a horizontal shear preserves smoothness. -/
theorem contDiff_xShearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {γ : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => xShearMap χ (γ t) :=
  (hχ.comp (hγ.fst.prodMk hγ.snd.snd)).prodMk (hγ.snd.fst.prodMk hγ.snd.snd)

/-- The image of a tangle under a horizontal shear `(x, y, z) ↦ (χ (x, z), y, z)` of its box. -/
noncomputable def xShear (T : TangleB a c) (χ : ℝ × ℝ → ℝ) (h : IsXShear χ T.width) :
    TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := xShearMap χ (T.arc i t)
  circle j t := xShearMap χ (T.circle j t)
  arc_contDiff i := contDiff_xShearMap h.contDiff (T.arc_contDiff i)
  circle_contDiff j := contDiff_xShearMap h.contDiff (T.circle_contDiff j)
  circle_periodic j t := by
    show xShearMap χ (T.circle j (t + 1)) = _
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht := by
    rw [(hasDerivAt_xShearMap h.contDiff
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).deriv]
    exact fun h0 => T.arc_deriv_ne_zero i t ht (h.xShearVec_eq_zero h0)
  circle_deriv_ne_zero j t := by
    rw [(hasDerivAt_xShearMap h.contDiff
      (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt).deriv]
    exact fun h0 => T.circle_deriv_ne_zero j t (h.xShearVec_eq_zero h0)
  arc_injective i i' t ht t' ht' he := T.arc_injective i i' t ht t' ht' (h.xShearMap_injective he)
  circle_injective j j' t ht t' ht' he :=
    T.circle_injective j j' t ht t' ht' (h.xShearMap_injective he)
  arc_ne_circle i j t ht t' he := T.arc_ne_circle i j t ht t' (h.xShearMap_injective he)
  arc_mem_openBox i t ht := h.xShearMap_mem_openBox (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t := h.xShearMap_mem_openBox (T.circle_mem_openBox j t)
  arc_zero_mem i := h.xShearMap_mem_endLines (T.arc_zero_mem i)
  arc_one_mem i := h.xShearMap_mem_endLines (T.arc_one_mem i)

section Shear

variable {T T' : TangleB a c} {χ : ℝ × ℝ → ℝ}

/-- The arcs of a sheared tangle. -/
theorem xShear_arc (T : TangleB a c) (h : IsXShear χ T.width) (i : Fin a) (t : ℝ) :
    (T.xShear χ h).arc i t = xShearMap χ (T.arc i t) :=
  rfl

/-- The closed components of a sheared tangle. -/
theorem xShear_circle (T : TangleB a c) (h : IsXShear χ T.width) (j : Fin c) (t : ℝ) :
    (T.xShear χ h).circle j t = xShearMap χ (T.circle j t) :=
  rfl

/-- The velocity of an arc of a sheared tangle. -/
theorem deriv_xShear_arc (T : TangleB a c) (h : IsXShear χ T.width) (i : Fin a) (t : ℝ) :
    deriv ((T.xShear χ h).arc i) t = xShearVec χ (T.arc i t) (deriv (T.arc i) t) :=
  (hasDerivAt_xShearMap h.contDiff
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).deriv

/-- The velocity of a closed component of a sheared tangle. -/
theorem deriv_xShear_circle (T : TangleB a c) (h : IsXShear χ T.width) (j : Fin c) (t : ℝ) :
    deriv ((T.xShear χ h).circle j) t = xShearVec χ (T.circle j t) (deriv (T.circle j) t) :=
  (hasDerivAt_xShearMap h.contDiff
    (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt).deriv

/-- The oriented image of a sheared tangle is the image of the oriented image of the tangle
under the shear and its differential. -/
theorem orientedCarrier_xShear (T : TangleB a c) (h : IsXShear χ T.width) :
    (T.xShear χ h).orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (xShearMap χ q.1, xShearVec χ q.1 q.2)) ''
        T.orientedCarrier := by
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨(T.arc i t, k • deriv (T.arc i) t), Or.inl ⟨i, t, ht, k, hk, rfl⟩, ?_⟩
      rw [deriv_xShear_arc, xShear_arc]
      exact Prod.ext rfl (xShearVec_smul _ _ _ _)
    · refine ⟨(T.circle j t, k • deriv (T.circle j) t), Or.inr ⟨j, t, k, hk, rfl⟩, ?_⟩
      rw [deriv_xShear_circle, xShear_circle]
      exact Prod.ext rfl (xShearVec_smul _ _ _ _)
  · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, rfl⟩
    · refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [deriv_xShear_arc, xShear_arc]
      exact Prod.ext rfl (xShearVec_smul _ _ _ _)
    · refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [deriv_xShear_circle, xShear_circle]
      exact Prod.ext rfl (xShearVec_smul _ _ _ _)

/-- Shearing two tangles that differ by a change of parametrisation in the same way gives
tangles that differ by the same change of parametrisation. -/
theorem IsReparam.xShear (h : T.IsReparam T') (hχ : IsXShear χ T.width)
    (hχ' : IsXShear χ T'.width) : (T.xShear χ hχ).IsReparam (T'.xShear χ hχ') := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨σ, τ, φ, ψ, IsReparamVia.of_forall h.width_eq h.height_eq
    (fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩)⟩
  · rw [xShear_arc, xShear_arc, h.arc_eq i ht]
  · rw [xShear_circle, xShear_circle, h.circle_eq j t]

/-- Shearing the members of a smooth family of tangles by a smooth family of shears gives a
smooth family of tangles. -/
theorem IsSmoothFamily.xShear {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) {X : ℝ → ℝ × ℝ → ℝ}
    (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2) (hs : ∀ s, IsXShear (X s) (F s).width) :
    IsSmoothFamily fun s => (F s).xShear (X s) (hs s) := by
  have key : ∀ Γ : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Γ →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => xShearMap (X p.1) (Γ p) := by
    intro Γ hΓ
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, ((Γ p).1, (Γ p).2.2)) :=
      contDiff_fst.prodMk (hΓ.fst.prodMk hΓ.snd.snd)
    exact (hX.comp h1).prodMk (hΓ.snd.fst.prodMk hΓ.snd.snd)
  exact IsSmoothFamily.of_forall (fun s => hF.width_eq s 0) (fun s => hF.height_eq s 0)
    (fun i => key _ (hF.contDiff_arc i)) (fun j => key _ (hF.contDiff_circle j))

/-- The segment from the identity to a horizontal shear consists of horizontal shears. -/
theorem IsXShear.lerp_id {w : ℝ} (h : IsXShear χ w) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsXShear (fun p => p.1 + u * (χ p - p.1)) w where
  contDiff := contDiff_fst.add (contDiff_const.mul (h.contDiff.sub contDiff_fst))
  isIncrDiffeo z := (h.isIncrDiffeo z).lerp_id hu0 hu1
  apply_zero z := by
    show (0 : ℝ) + u * (χ (0, z) - 0) = 0
    rw [h.apply_zero]
    ring
  apply_width z := by
    show w + u * (χ (w, z) - w) = w
    rw [h.apply_width]
    ring

/-- A tangle is joined to its image under a horizontal shear by the smooth family of its images
under the shears between the identity and that shear. -/
theorem exists_isSmoothFamily_xShear (T : TangleB a c) (h : IsXShear χ T.width) :
    ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧
      (F 1).IsReparam (T.xShear χ h) ∧
      ∀ s i t, (F s).arc i t = ((T.arc i t).1 + Real.smoothTransition s *
        (χ ((T.arc i t).1, (T.arc i t).2.2) - (T.arc i t).1), (T.arc i t).2.1,
          (T.arc i t).2.2) := by
  have hl : ∀ s : ℝ, IsXShear (fun p => p.1 + Real.smoothTransition s * (χ p - p.1)) T.width :=
    fun s => h.lerp_id (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      q.2.1 + Real.smoothTransition q.1 * (χ q.2 - q.2.1) :=
    contDiff_snd.fst.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((h.contDiff.comp contDiff_snd).sub contDiff_snd.fst))
  refine ⟨fun s => T.xShear _ (hl s), (isSmoothFamily_const T).xShear hX hl, ?_, ?_,
    fun s i t => rfl⟩
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · show ((T.arc i t).1 + Real.smoothTransition 0 *
        (χ ((T.arc i t).1, (T.arc i t).2.2) - (T.arc i t).1), (T.arc i t).2.1,
          (T.arc i t).2.2) = T.arc i t
      rw [Real.smoothTransition.zero]
      ext <;> simp
    · show ((T.circle j t).1 + Real.smoothTransition 0 *
        (χ ((T.circle j t).1, (T.circle j t).2.2) - (T.circle j t).1), (T.circle j t).2.1,
          (T.circle j t).2.2) = T.circle j t
      rw [Real.smoothTransition.zero]
      ext <;> simp
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · show xShearMap χ (T.arc i t) = ((T.arc i t).1 + Real.smoothTransition 1 *
        (χ ((T.arc i t).1, (T.arc i t).2.2) - (T.arc i t).1), (T.arc i t).2.1,
          (T.arc i t).2.2)
      rw [Real.smoothTransition.one]
      ext <;> simp [xShearMap]
    · show xShearMap χ (T.circle j t) = ((T.circle j t).1 + Real.smoothTransition 1 *
        (χ ((T.circle j t).1, (T.circle j t).2.2) - (T.circle j t).1), (T.circle j t).2.1,
          (T.circle j t).2.2)
      rw [Real.smoothTransition.one]
      ext <;> simp [xShearMap]

/-- A tangle is isotopic with free ends to its image under a horizontal shear of its box. -/
theorem freeEndIsotopic_xShear (T : TangleB a c) (h : IsXShear χ T.width) :
    T.FreeEndIsotopic (T.xShear χ h) := by
  obtain ⟨F, hF, h0, h1, -⟩ := T.exists_isSmoothFamily_xShear h
  exact ⟨T, IsRescaling.refl T, F, hF, h0, h1⟩

end Shear

end TangleB
