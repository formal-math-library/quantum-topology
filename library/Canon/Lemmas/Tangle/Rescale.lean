/-
Rescalings of the box of a tangle: the rescaled tangle `TangleB.rescale`, its compatibility with
changes of parametrisation, and the fact that `TangleB.IsRescaling` is an equivalence relation.
-/
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.Reparam

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The map `(x, y, z) ↦ (f x, y, g z)` -/

/-- The derivative of a curve composed with `(x, y, z) ↦ (f x, y, g z)`. -/
theorem hasDerivAt_scale {f g : ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {f' g' : ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f f' (γ t).1) (hg : HasDerivAt g g' (γ t).2.2) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun t => (f (γ t).1, (γ t).2.1, g (γ t).2.2)) (f' * v.1, v.2.1, g' * v.2.2) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t => (γ t).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h21 : HasDerivAt (fun t => (γ t).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h22 : HasDerivAt (fun t => (γ t).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact (hf.comp t h1).prodMk (h21.prodMk (hg.comp t h22))

/-- A curve with non-zero velocity keeps a non-zero velocity after composition with
`(x, y, z) ↦ (f x, y, g z)`, for `f`, `g` increasing diffeomorphisms of the line. -/
theorem deriv_scale_ne_zero {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : deriv γ t ≠ 0) :
    deriv (fun t => (f (γ t).1, (γ t).2.1, g (γ t).2.2)) t ≠ 0 := by
  have hd : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
  rw [(hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _) hd).deriv]
  intro h0
  apply ht
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at e1 e2 e3
  refine Prod.ext ?_ (Prod.ext e2 ?_)
  · exact e1.resolve_left (hf.deriv_pos _).ne'
  · exact e3.resolve_left (hg.deriv_pos _).ne'

/-- The map `(x, y, z) ↦ (f x, y, g z)` is injective for `f`, `g` increasing diffeomorphisms of
the line. -/
theorem scale_injective {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    {p q : ℝ × ℝ × ℝ} (h : (f p.1, p.2.1, g p.2.2) = (f q.1, q.2.1, g q.2.2)) : p = q := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  exact Prod.ext (hf.strictMono.injective e1) (Prod.ext e2 (hg.strictMono.injective e3))

/-- The map `(x, y, z) ↦ (f x, y, g z)` carries the open box of width `w` and height `h` into
the open box of width `f w` and height `g h`. -/
theorem scale_mem_openBox {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h) :
    (f p.1, p.2.1, g p.2.2) ∈ openBox (f w) (g h) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨?_, hf.strictMono h2, h3, h4, ?_, hg.strictMono h6⟩
  · show 0 < f p.1
    rw [← hf0]
    exact hf.strictMono h1
  · show 0 < g p.2.2
    rw [← hg0]
    exact hg.strictMono h5

/-- The map `(x, y, z) ↦ (f x, y, g z)` carries the end lines of the box of width `w` and height
`h` into those of the box of width `f w` and height `g h`. -/
theorem scale_mem_endLines {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) :
    (f p.1, p.2.1, g p.2.2) ∈ endLines (f w) (g h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨?_, hf.strictMono h2, h3, ?_⟩
  · show 0 < f p.1
    rw [← hf0]
    exact hf.strictMono h1
  · show g p.2.2 = 0 ∨ g p.2.2 = g h
    rcases h4 with h4 | h4
    · left
      rw [h4, hg0]
    · right
      rw [h4]

/-- Composition with `(x, y, z) ↦ (f x, y, g z)` preserves smoothness. -/
theorem contDiff_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) {γ : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => (f (γ t).1, (γ t).2.1, g (γ t).2.2) :=
  (hf.contDiff.comp hγ.fst).prodMk (hγ.snd.fst.prodMk (hg.contDiff.comp hγ.snd.snd))

/-! ### The rescaled tangle -/

/-- The image of a tangle under the rescaling `(x, y, z) ↦ (f x, y, g z)` of its box, where `f`
and `g` are increasing diffeomorphisms of the line fixing `0`. -/
noncomputable def rescale (T : TangleB a c) (f g : ℝ → ℝ) (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) : TangleB a c where
  width := f T.width
  height := g T.height
  width_pos := by
    rw [← hf0]
    exact hf.strictMono T.width_pos
  height_pos := by
    rw [← hg0]
    exact hg.strictMono T.height_pos
  arc i t := (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2)
  circle j t := (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2)
  arc_contDiff i := contDiff_scale hf hg (T.arc_contDiff i)
  circle_contDiff j := contDiff_scale hf hg (T.circle_contDiff j)
  circle_periodic j t := by
    show (f (T.circle j (t + 1)).1, (T.circle j (t + 1)).2.1, g (T.circle j (t + 1)).2.2) = _
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht :=
    deriv_scale_ne_zero hf hg (T.arc_contDiff i) (T.arc_deriv_ne_zero i t ht)
  circle_deriv_ne_zero j t :=
    deriv_scale_ne_zero hf hg (T.circle_contDiff j) (T.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' he := T.arc_injective i i' t ht t' ht' (scale_injective hf hg he)
  circle_injective j j' t ht t' ht' he :=
    T.circle_injective j j' t ht t' ht' (scale_injective hf hg he)
  arc_ne_circle i j t ht t' he := T.arc_ne_circle i j t ht t' (scale_injective hf hg he)
  arc_mem_openBox i t ht := scale_mem_openBox hf hg hf0 hg0 (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t := scale_mem_openBox hf hg hf0 hg0 (T.circle_mem_openBox j t)
  arc_zero_mem i := scale_mem_endLines hf hf0 hg0 (T.arc_zero_mem i)
  arc_one_mem i := scale_mem_endLines hf hf0 hg0 (T.arc_one_mem i)

section Via

variable {T T' : TangleB a c} {f g : ℝ → ℝ}

/-- The horizontal part of a rescaling is an increasing diffeomorphism of the line. -/
theorem IsRescalingVia.diffeo_fst (h : T.IsRescalingVia T' f g) : IsIncrDiffeo f :=
  h.1

/-- The vertical part of a rescaling is an increasing diffeomorphism of the line. -/
theorem IsRescalingVia.diffeo_snd (h : T.IsRescalingVia T' f g) : IsIncrDiffeo g :=
  h.2.1

/-- The horizontal part of a rescaling fixes `0`. -/
theorem IsRescalingVia.fst_zero (h : T.IsRescalingVia T' f g) : f 0 = 0 :=
  h.2.2.1

/-- The horizontal part of a rescaling carries the width to the width. -/
theorem IsRescalingVia.fst_width (h : T.IsRescalingVia T' f g) : f T.width = T'.width :=
  h.2.2.2.1

/-- The vertical part of a rescaling fixes `0`. -/
theorem IsRescalingVia.snd_zero (h : T.IsRescalingVia T' f g) : g 0 = 0 :=
  h.2.2.2.2.1

/-- The vertical part of a rescaling carries the height to the height. -/
theorem IsRescalingVia.snd_height (h : T.IsRescalingVia T' f g) : g T.height = T'.height :=
  h.2.2.2.2.2.1

/-- The arcs of the second tangle are the rescaled arcs of the first. -/
theorem IsRescalingVia.arc_eq (h : T.IsRescalingVia T' f g) (i : Fin a) (t : ℝ) :
    T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2) :=
  h.2.2.2.2.2.2.1 i t

/-- The closed components of the second tangle are the rescaled closed components of the
first. -/
theorem IsRescalingVia.circle_eq (h : T.IsRescalingVia T' f g) (j : Fin c) (t : ℝ) :
    T'.circle j t = (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2) :=
  h.2.2.2.2.2.2.2 j t

/-- The data of a rescaling, clause by clause. -/
theorem IsRescalingVia.of_forall (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hfw : f T.width = T'.width) (hg0 : g 0 = 0) (hgh : g T.height = T'.height)
    (harc : ∀ i t, T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (hcirc : ∀ j t, T'.circle j t =
      (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2)) :
    T.IsRescalingVia T' f g :=
  ⟨hf, hg, hf0, hfw, hg0, hgh, harc, hcirc⟩

/-- The rescaled tangle is a rescaling of the tangle. -/
theorem isRescalingVia_rescale (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : T.IsRescalingVia (T.rescale f g hf hg hf0 hg0) f g :=
  IsRescalingVia.of_forall hf hg hf0 rfl hg0 rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- A rescaling of a tangle by `f` and `g` is the rescaled tangle. -/
theorem IsRescalingVia.eq_rescale (h : T.IsRescalingVia T' f g) :
    T' = T.rescale f g h.diffeo_fst h.diffeo_snd h.fst_zero h.snd_zero :=
  ext_of h.fst_width.symm h.snd_height.symm (fun i t => h.arc_eq i t) (fun j t => h.circle_eq j t)

end Via

/-- A rescaling determines the rescaled tangle. -/
theorem IsRescalingVia.unique {T T₁ T₂ : TangleB a c} {f g : ℝ → ℝ} (h₁ : T.IsRescalingVia T₁ f g)
    (h₂ : T.IsRescalingVia T₂ f g) : T₁ = T₂ :=
  ext_of (h₁.fst_width.symm.trans h₂.fst_width) (h₁.snd_height.symm.trans h₂.snd_height)
    (fun i t => (h₁.arc_eq i t).trans (h₂.arc_eq i t).symm)
    (fun j t => (h₁.circle_eq j t).trans (h₂.circle_eq j t).symm)

/-- Rescaling a tangle by `f`, `g` and then by the inverse maps gives the tangle back. -/
theorem rescale_rescale_invFun (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf0' : Function.invFun f 0 = 0)
    (hg0' : Function.invFun g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).rescale (Function.invFun f) (Function.invFun g) hf.invFun
      hg.invFun hf0' hg0' = T :=
  ext_of (hf.invFun_apply _) (hg.invFun_apply _)
    (fun _ _ => Prod.ext (hf.invFun_apply _) (Prod.ext rfl (hg.invFun_apply _)))
    (fun _ _ => Prod.ext (hf.invFun_apply _) (Prod.ext rfl (hg.invFun_apply _)))

/-- The inverse of an increasing diffeomorphism of the line fixing `0` fixes `0`. -/
theorem IsIncrDiffeo.invFun_zero {f : ℝ → ℝ} (hf : IsIncrDiffeo f) (hf0 : f 0 = 0) :
    Function.invFun f 0 = 0 := by
  conv_lhs => rw [← hf0]
  exact hf.invFun_apply 0

/-! ### Rescaling is an equivalence relation -/

/-- Every tangle is a rescaling of itself. -/
theorem IsRescaling.refl (T : TangleB a c) : T.IsRescaling T :=
  ⟨fun t => t, fun t => t, IsRescalingVia.of_forall isIncrDiffeo_id isIncrDiffeo_id rfl rfl rfl
    rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- Rescaling is symmetric. -/
theorem IsRescaling.symm {T T' : TangleB a c} (h : T.IsRescaling T') : T'.IsRescaling T := by
  obtain ⟨f, g, h⟩ := h
  have hf := h.diffeo_fst
  have hg := h.diffeo_snd
  refine ⟨Function.invFun f, Function.invFun g, IsRescalingVia.of_forall hf.invFun hg.invFun
    (hf.invFun_zero h.fst_zero) ?_ (hg.invFun_zero h.snd_zero) ?_ (fun i t => ?_) (fun j t => ?_)⟩
  · rw [← h.fst_width, hf.invFun_apply]
  · rw [← h.snd_height, hg.invFun_apply]
  · rw [h.arc_eq i t]
    exact Prod.ext (hf.invFun_apply _).symm (Prod.ext rfl (hg.invFun_apply _).symm)
  · rw [h.circle_eq j t]
    exact Prod.ext (hf.invFun_apply _).symm (Prod.ext rfl (hg.invFun_apply _).symm)

/-- A rescaling of a rescaling is a rescaling. -/
theorem IsRescaling.trans {T T' T'' : TangleB a c} (h₁ : T.IsRescaling T')
    (h₂ : T'.IsRescaling T'') : T.IsRescaling T'' := by
  obtain ⟨f₁, g₁, h₁⟩ := h₁
  obtain ⟨f₂, g₂, h₂⟩ := h₂
  refine ⟨fun t => f₂ (f₁ t), fun t => g₂ (g₁ t), IsRescalingVia.of_forall
    (h₂.diffeo_fst.comp h₁.diffeo_fst) (h₂.diffeo_snd.comp h₁.diffeo_snd) ?_ ?_ ?_ ?_
    (fun i t => ?_) (fun j t => ?_)⟩
  · show f₂ (f₁ 0) = 0
    rw [h₁.fst_zero, h₂.fst_zero]
  · show f₂ (f₁ T.width) = T''.width
    rw [h₁.fst_width, h₂.fst_width]
  · show g₂ (g₁ 0) = 0
    rw [h₁.snd_zero, h₂.snd_zero]
  · show g₂ (g₁ T.height) = T''.height
    rw [h₁.snd_height, h₂.snd_height]
  · rw [h₂.arc_eq i t, h₁.arc_eq i t]
  · rw [h₂.circle_eq j t, h₁.circle_eq j t]

/-- Rescaling is an equivalence relation on the tangles with given numbers of components. -/
theorem isRescaling_equivalence : Equivalence (IsRescaling (a := a) (c := c)) :=
  ⟨IsRescaling.refl, IsRescaling.symm, IsRescaling.trans⟩

/-! ### Rescaling and change of parametrisation -/

/-- Rescaled reparametrisations are reparametrisations of the rescaled tangle. -/
theorem IsReparam.rescale {T T' : TangleB a c} (h : T.IsReparam T') {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).IsReparam (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨σ, τ, φ, ψ, IsReparamVia.of_forall (congrArg f h.width_eq) (congrArg g h.height_eq)
    (fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩)⟩
  · show (f (T'.arc (σ i) t).1, (T'.arc (σ i) t).2.1, g (T'.arc (σ i) t).2.2) = _
    rw [h.arc_eq i ht]
    rfl
  · show (f (T'.circle (τ j) t).1, (T'.circle (τ j) t).2.1, g (T'.circle (τ j) t).2.2) = _
    rw [h.circle_eq j t]
    rfl

end TangleB
