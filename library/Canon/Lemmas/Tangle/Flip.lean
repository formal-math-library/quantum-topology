import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Zigzag

/-!
# Reflections of a tangle in the middle of its box

A tangle in the box of width `w` and height `h` can be reflected in the plane `x = w / 2`, which
exchanges left and right, and in the plane `z = h / 2`, which exchanges top and bottom; doing
both turns the drawing of the tangle upside down. The reflections keep changes of
parametrisation, rescalings of the box and smooth families, of which the relations of isotopy
are made. The exchange of left and right reverses the order of the factors of a tensor product,
and the exchange of top and bottom reverses the order of the factors of a product.

## Main definitions

* `TangleB.flipPoint fx fz w h`: the reflection of the box, `x ↦ w - x` for `fx = true` and
  `z ↦ h - z` for `fz = true`; `TangleB.flipVec fx fz` is its differential.
* `TangleB.flip fx fz T`: the image of the tangle `T` under the reflection of its box.

## Main results

* `TangleB.mem_orientedCarrier_flip`: the oriented image of the reflected tangle.
* `TangleB.IsTensor.flip_false`, `TangleB.IsTensor.flip_true`, `TangleB.IsProduct.flip_false`,
  `TangleB.IsProduct.flip_true`: reflections of tensor products and of products.
* `TangleB.IsReparamVia.flip`, `TangleB.IsRescalingVia.flip`, `TangleB.IsSmoothFamily.flip`:
  reflections of changes of parametrisation, of rescalings and of smooth families.
* `TangleB.flip_false_cap`, `TangleB.flip_true_cap`, `TangleB.flip_false_cup`,
  `TangleB.flip_true_cup`, `TangleB.flip_true_true_crossing`,
  `TangleB.flip_true_false_crossing_isReparam`, `TangleB.flip_false_true_crossing_isReparam`,
  `TangleB.flip_false_strands_singleton`, `TangleB.flip_true_strands_singleton`: the reflections
  of the elementary tangles.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The reflections -/

/-- The coordinate `x` of a point of the interval from `0` to `l` or, for `b = true`, the
coordinate `l - x` of its mirror image in the middle of the interval. -/
def flipCoord (b : Bool) (l x : ℝ) : ℝ :=
  if b then l - x else x

/-- The reflection of an interval is an involution. -/
theorem flipCoord_flipCoord (b : Bool) (l x : ℝ) : flipCoord b l (flipCoord b l x) = x := by
  cases b <;> simp [flipCoord]

/-- The reflection of an interval keeps its interior. -/
theorem flipCoord_mem_Ioo {b : Bool} {l x : ℝ} (h : x ∈ Ioo 0 l) : flipCoord b l x ∈ Ioo 0 l := by
  cases b
  · exact h
  · exact ⟨sub_pos.2 h.2, by show l - x < l; linarith [h.1]⟩

/-- The reflection of an interval keeps the set of its two end points. -/
theorem flipCoord_eq_zero_or {b : Bool} {l x : ℝ} (h : x = 0 ∨ x = l) :
    flipCoord b l x = 0 ∨ flipCoord b l x = l := by
  cases b
  · exact h
  · rcases h with rfl | rfl
    · exact Or.inr (sub_zero l)
    · exact Or.inl (sub_self _)

/-- The reflection of a smooth function with values in an interval is smooth. -/
theorem contDiff_flipCoord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Bool)
    (l : ℝ) {f : E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => flipCoord b l (f x) := by
  cases b
  · exact h
  · exact contDiff_const.sub h

/-- The derivative of the reflection of a function with values in an interval. -/
theorem hasDerivAt_flipCoord_comp (b : Bool) (l : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => flipCoord b l (f s)) (negParam b f') t := by
  cases b
  · exact h
  · exact h.const_sub l

/-- The reflection of the box of width `w` and height `h` in its middle: in the plane
`x = w / 2` for `fx = true`, in the plane `z = h / 2` for `fz = true`, in both, or in none. -/
def flipPoint (fx fz : Bool) (w h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (flipCoord fx w p.1, p.2.1, flipCoord fz h p.2.2)

/-- The reflection of vectors that belongs to `flipPoint`: its differential. -/
def flipVec (fx fz : Bool) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (negParam fx v.1, v.2.1, negParam fz v.2.2)

/-- The reflection of the box is an involution. -/
theorem flipPoint_flipPoint (fx fz : Bool) (w h : ℝ) (p : ℝ × ℝ × ℝ) :
    flipPoint fx fz w h (flipPoint fx fz w h p) = p := by
  simp [flipPoint, flipCoord_flipCoord]

/-- The reflection of the box is injective. -/
theorem flipPoint_injective (fx fz : Bool) (w h : ℝ) : Function.Injective (flipPoint fx fz w h) :=
  fun p q e => by
    have e2 := congrArg (flipPoint fx fz w h) e
    rwa [flipPoint_flipPoint, flipPoint_flipPoint] at e2

/-- The reflection of vectors is an involution. -/
theorem flipVec_flipVec (fx fz : Bool) (v : ℝ × ℝ × ℝ) : flipVec fx fz (flipVec fx fz v) = v := by
  simp [flipVec, negParam_negParam]

/-- The reflection of vectors is injective. -/
theorem flipVec_injective (fx fz : Bool) : Function.Injective (flipVec fx fz) := fun p q e => by
  have e2 := congrArg (flipVec fx fz) e
  rwa [flipVec_flipVec, flipVec_flipVec] at e2

/-- The reflection of vectors fixes the origin. -/
theorem flipVec_zero (fx fz : Bool) : flipVec fx fz 0 = 0 := by
  cases fx <;> cases fz <;> simp [flipVec, negParam]

/-- The reflection of vectors commutes with multiplication by a number. -/
theorem flipVec_smul (fx fz : Bool) (k : ℝ) (v : ℝ × ℝ × ℝ) :
    flipVec fx fz (k • v) = k • flipVec fx fz v := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · cases fx <;> simp [flipVec, negParam]
  · cases fz <;> simp [flipVec, negParam]

/-- The reflection of vectors fixes the vector of the blackboard framing. -/
theorem flipVec_blackboard (fx fz : Bool) : flipVec fx fz (0, -1, 0) = (0, -1, 0) := by
  cases fx <;> cases fz <;> simp [flipVec, negParam]

/-- The reflection of a smooth family of vectors is smooth. -/
theorem contDiff_flipVec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fx fz : Bool) {γ : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => flipVec fx fz (γ t) :=
  ((negParam_contDiff fx).comp hγ.fst).prodMk
    (hγ.snd.fst.prodMk ((negParam_contDiff fz).comp hγ.snd.snd))

/-- The reflection of the box keeps the open box. -/
theorem flipPoint_mem_openBox (fx fz : Bool) {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h) :
    flipPoint fx fz w h p ∈ openBox w h :=
  ⟨(flipCoord_mem_Ioo ⟨hp.1, hp.2.1⟩).1, (flipCoord_mem_Ioo ⟨hp.1, hp.2.1⟩).2, hp.2.2.1,
    hp.2.2.2.1, (flipCoord_mem_Ioo ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩).1,
    (flipCoord_mem_Ioo ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩).2⟩

/-- The reflection of the box keeps the lines of the end points. -/
theorem flipPoint_mem_endLines (fx fz : Bool) {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) :
    flipPoint fx fz w h p ∈ endLines w h :=
  ⟨(flipCoord_mem_Ioo ⟨hp.1, hp.2.1⟩).1, (flipCoord_mem_Ioo ⟨hp.1, hp.2.1⟩).2, hp.2.2.1,
    flipCoord_eq_zero_or hp.2.2.2⟩

/-- The reflection of a smooth map into the box is smooth. -/
theorem contDiff_flipPoint_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fx fz : Bool) (w h : ℝ) {γ : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => flipPoint fx fz w h (γ t) :=
  (contDiff_flipCoord_comp fx w hγ.fst).prodMk
    (hγ.snd.fst.prodMk (contDiff_flipCoord_comp fz h hγ.snd.snd))

/-- The velocity of a reflected curve is the reflected velocity. -/
theorem deriv_flipPoint_comp (fx fz : Bool) (w h : ℝ) {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s => flipPoint fx fz w h (γ s)) t = flipVec fx fz (deriv γ t) := by
  have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t := hγ.hasDerivAt.fst
  have h2 : HasDerivAt (fun s => (γ s).2.1) (deriv γ t).2.1 t := hγ.hasDerivAt.snd.fst
  have h3 : HasDerivAt (fun s => (γ s).2.2) (deriv γ t).2.2 t := hγ.hasDerivAt.snd.snd
  exact ((hasDerivAt_flipCoord_comp fx w h1).prodMk
    (h2.prodMk (hasDerivAt_flipCoord_comp fz h h3))).deriv

/-! ### The reflected tangle -/

/-- The tangle reflected in the middle of its box: every point `(x, y, z)` of the tangle is
moved to `(w - x, y, z)` for `fx = true`, so that left and right are exchanged, and to
`(x, y, h - z)` for `fz = true`, so that top and bottom are exchanged; for both, the tangle is
turned upside down in the plane of the drawing. -/
def flip (fx fz : Bool) (T : TangleB a c) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := flipPoint fx fz T.width T.height (T.arc i t)
  circle j t := flipPoint fx fz T.width T.height (T.circle j t)
  arc_contDiff i := contDiff_flipPoint_comp fx fz _ _ (T.arc_contDiff i)
  circle_contDiff j := contDiff_flipPoint_comp fx fz _ _ (T.circle_contDiff j)
  circle_periodic j t := by
    show flipPoint fx fz _ _ (T.circle j (t + 1)) = flipPoint fx fz _ _ (T.circle j t)
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht h := by
    rw [deriv_flipPoint_comp fx fz _ _
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt] at h
    exact T.arc_deriv_ne_zero i t ht (flipVec_injective fx fz (h.trans (flipVec_zero fx fz).symm))
  circle_deriv_ne_zero j t h := by
    rw [deriv_flipPoint_comp fx fz _ _
      ((T.circle_contDiff j).differentiable (by simp)).differentiableAt] at h
    exact T.circle_deriv_ne_zero j t (flipVec_injective fx fz (h.trans (flipVec_zero fx fz).symm))
  arc_injective i i' t ht t' ht' h :=
    T.arc_injective i i' t ht t' ht' (flipPoint_injective fx fz _ _ h)
  circle_injective j j' t ht t' ht' h :=
    T.circle_injective j j' t ht t' ht' (flipPoint_injective fx fz _ _ h)
  arc_ne_circle i j t ht t' h := T.arc_ne_circle i j t ht t' (flipPoint_injective fx fz _ _ h)
  arc_mem_openBox i t ht := flipPoint_mem_openBox fx fz (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t := flipPoint_mem_openBox fx fz (T.circle_mem_openBox j t)
  arc_zero_mem i := flipPoint_mem_endLines fx fz (T.arc_zero_mem i)
  arc_one_mem i := flipPoint_mem_endLines fx fz (T.arc_one_mem i)

/-- Reflecting twice gives the tangle back. -/
theorem flip_flip (fx fz : Bool) (T : TangleB a c) : (T.flip fx fz).flip fx fz = T :=
  ext_of rfl rfl (fun _ _ => flipPoint_flipPoint fx fz _ _ _)
    (fun _ _ => flipPoint_flipPoint fx fz _ _ _)

/-- The velocity of an arc of the reflected tangle. -/
theorem deriv_flip_arc (fx fz : Bool) (T : TangleB a c) (i : Fin a) (t : ℝ) :
    deriv ((T.flip fx fz).arc i) t = flipVec fx fz (deriv (T.arc i) t) :=
  deriv_flipPoint_comp fx fz _ _ ((T.arc_contDiff i).differentiable (by simp)).differentiableAt

/-- The velocity of a closed curve of the reflected tangle. -/
theorem deriv_flip_circle (fx fz : Bool) (T : TangleB a c) (j : Fin c) (t : ℝ) :
    deriv ((T.flip fx fz).circle j) t = flipVec fx fz (deriv (T.circle j) t) :=
  deriv_flipPoint_comp fx fz _ _ ((T.circle_contDiff j).differentiable (by simp)).differentiableAt

/-- A point with a direction lies in the oriented image of the reflected tangle exactly when
the reflected point with the reflected direction lies in the oriented image of the tangle. -/
theorem mem_orientedCarrier_flip (fx fz : Bool) (T : TangleB a c) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ (T.flip fx fz).orientedCarrier ↔
      (flipPoint fx fz T.width T.height p, flipVec fx fz v) ∈ T.orientedCarrier := by
  constructor
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [deriv_flip_arc, ← flipVec_smul, flipVec_flipVec,
        show flipPoint fx fz T.width T.height ((T.flip fx fz).arc i t) = T.arc i t from
          flipPoint_flipPoint fx fz _ _ _]
      exact T.mem_orientedCarrier_arc i ht hk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [deriv_flip_circle, ← flipVec_smul, flipVec_flipVec,
        show flipPoint fx fz T.width T.height ((T.flip fx fz).circle j t) = T.circle j t from
          flipPoint_flipPoint fx fz _ _ _]
      exact T.mem_orientedCarrier_circle j t hk
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Or.inl ⟨i, t, ht, k, hk, Prod.ext ?_ ?_⟩
      · show p = flipPoint fx fz T.width T.height (T.arc i t)
        rw [← e1, flipPoint_flipPoint]
      · show v = k • deriv ((T.flip fx fz).arc i) t
        rw [deriv_flip_arc, ← flipVec_smul, ← e2, flipVec_flipVec]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Or.inr ⟨j, t, k, hk, Prod.ext ?_ ?_⟩
      · show p = flipPoint fx fz T.width T.height (T.circle j t)
        rw [← e1, flipPoint_flipPoint]
      · show v = k • deriv ((T.flip fx fz).circle j) t
        rw [deriv_flip_circle, ← flipVec_smul, ← e2, flipVec_flipVec]

/-! ### Tensor products and products -/

section Operations

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- Without the exchange of left and right, the reflected tensor product is a tensor product
of the reflected factors. -/
theorem IsTensor.flip_false (h : IsTensor T₁ T₂ T) (fz : Bool) :
    IsTensor (T₁.flip false fz) (T₂.flip false fz) (T.flip false fz) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  ext ⟨p, v⟩
  rw [mem_orientedCarrier_flip, h.mem_orientedCarrier_iff, mem_union, mem_image_add_iff,
    mem_orientedCarrier_flip, mem_orientedCarrier_flip]
  have e1 : flipPoint false fz T.width T.height p = flipPoint false fz T₁.width T₁.height p := by
    rw [h.height_left]
    rfl
  have e2 : flipPoint false fz T.width T.height p - (T₁.width, 0, 0) =
      flipPoint false fz T₂.width T₂.height (p - ((T₁.flip false fz).width, 0, 0)) := by
    rw [h.height_right]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [flipPoint]
    · simp [flipPoint]
  rw [e2, e1]

/-- With the exchange of left and right, the reflected tensor product is a tensor product of
the reflected factors in the opposite order. -/
theorem IsTensor.flip_true (h : IsTensor T₁ T₂ T) (fz : Bool) :
    IsTensor (T₂.flip true fz) (T₁.flip true fz) (T.flip true fz) := by
  refine ⟨h.1.symm, h.height_right, h.width_eq.trans (add_comm _ _), ?_⟩
  ext ⟨p, v⟩
  rw [mem_orientedCarrier_flip, h.mem_orientedCarrier_iff, mem_union, mem_image_add_iff,
    mem_orientedCarrier_flip, mem_orientedCarrier_flip, or_comm]
  have e1 : flipPoint true fz T.width T.height p =
      flipPoint true fz T₁.width T₁.height (p - ((T₂.flip true fz).width, 0, 0)) := by
    rw [h.height_left, h.width_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show T₁.width + T₂.width - p.1 = T₁.width - (p.1 - T₂.width)
      ring
    · simp [flipPoint]
    · simp [flipPoint]
  have e2 : flipPoint true fz T.width T.height p - (T₁.width, 0, 0) =
      flipPoint true fz T₂.width T₂.height p := by
    rw [h.height_right, h.width_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show T₁.width + T₂.width - p.1 - T₁.width = T₂.width - p.1
      ring
    · simp [flipPoint]
    · simp [flipPoint]
  rw [e2, e1]

/-- Without the exchange of top and bottom, the reflected product is a product of the reflected
factors. -/
theorem IsProduct.flip_false (h : IsProduct T₁ T₂ T) (fx : Bool) :
    IsProduct (T₁.flip fx false) (T₂.flip fx false) (T.flip fx false) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x v => ?_, ?_⟩
  · rw [mem_orientedCarrier_flip, mem_orientedCarrier_flip]
    have e := h.ends_iff (flipCoord fx T₁.width x) (flipVec fx false v)
    rw [h.width_eq] at e ⊢
    exact e
  · ext ⟨p, v⟩
    rw [mem_orientedCarrier_flip, h.mem_orientedCarrier_iff, mem_union, mem_image_add_iff,
      mem_orientedCarrier_flip, mem_orientedCarrier_flip]
    have e1 : flipPoint fx false T.width T.height p = flipPoint fx false T₂.width T₂.height p := by
      rw [h.width_right]
      rfl
    have e2 : flipPoint fx false T.width T.height p - (0, 0, T₂.height) =
        flipPoint fx false T₁.width T₁.height (p - (0, 0, (T₂.flip fx false).height)) := by
      rw [h.width_left]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp [flipPoint]
      · simp [flipPoint]
    rw [e2, e1]

/-- With the exchange of top and bottom, the reflected product is a product of the reflected
factors in the opposite order. -/
theorem IsProduct.flip_true (h : IsProduct T₁ T₂ T) (fx : Bool) :
    IsProduct (T₂.flip fx true) (T₁.flip fx true) (T.flip fx true) := by
  refine ⟨h.1.symm, h.width_left, h.height_eq.trans (add_comm _ _), fun x v => ?_, ?_⟩
  · rw [mem_orientedCarrier_flip, mem_orientedCarrier_flip]
    have e := h.ends_iff (flipCoord fx T₁.width x) (flipVec fx true v)
    have e1 : flipPoint fx true T₂.width T₂.height (x, 0, 0) =
        (flipCoord fx T₁.width x, 0, T₂.height) := by
      rw [h.width_eq]
      exact Prod.ext rfl (Prod.ext rfl (sub_zero _))
    have e2 : flipPoint fx true T₁.width T₁.height (x, 0, (T₁.flip fx true).height) =
        (flipCoord fx T₁.width x, 0, 0) :=
      Prod.ext rfl (Prod.ext rfl (sub_self _))
    rw [e2, e1]
    exact e.symm
  · ext ⟨p, v⟩
    rw [mem_orientedCarrier_flip, h.mem_orientedCarrier_iff, mem_union, mem_image_add_iff,
      mem_orientedCarrier_flip, mem_orientedCarrier_flip, or_comm]
    have e1 : flipPoint fx true T.width T.height p =
        flipPoint fx true T₂.width T₂.height (p - (0, 0, (T₁.flip fx true).height)) := by
      rw [h.width_right, h.height_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [flipPoint]
      · simp [flipPoint]
      · show T₁.height + T₂.height - p.2.2 = T₂.height - (p.2.2 - T₁.height)
        ring
    have e2 : flipPoint fx true T.width T.height p - (0, 0, T₂.height) =
        flipPoint fx true T₁.width T₁.height p := by
      rw [h.width_left, h.height_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [flipPoint]
      · simp [flipPoint]
      · show T₁.height + T₂.height - p.2.2 - T₂.height = T₁.height - p.2.2
        ring
    rw [e2, e1]

end Operations

/-! ### Isotopies -/

section Isotopy

variable {T T' : TangleB a c}

/-- A change of parametrisation between two tangles is one between the reflected tangles. -/
theorem IsReparamVia.flip {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ}
    {ψ : Fin c → ℝ → ℝ} (h : T.IsReparamVia T' σ τ φ ψ) (fx fz : Bool) :
    (T.flip fx fz).IsReparamVia (T'.flip fx fz) σ τ φ ψ := by
  obtain ⟨hw, hh, hφ, hψ⟩ := h
  refine ⟨hw, hh, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, fun t ht => ?_⟩,
    fun j => ⟨(hψ j).1, (hψ j).2.1, fun t => ?_⟩⟩
  · show flipPoint fx fz T'.width T'.height (T'.arc (σ i) t) =
      flipPoint fx fz T.width T.height (T.arc i (φ i t))
    rw [(hφ i).2.2.2 t ht, hw, hh]
  · show flipPoint fx fz T'.width T'.height (T'.circle (τ j) t) =
      flipPoint fx fz T.width T.height (T.circle j (ψ j t))
    rw [(hψ j).2.2 t, hw, hh]

/-- An increasing diffeomorphism of the line conjugated by reflections of two intervals is an
increasing diffeomorphism, with the derivative of the given one at the reflected point. -/
theorem IsIncrDiffeo.flipCoord_conj {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (b : Bool) (l l' : ℝ) :
    IsIncrDiffeo (fun t => flipCoord b l' (φ (flipCoord b l t))) ∧
      ∀ t, deriv (fun t => flipCoord b l' (φ (flipCoord b l t))) t = deriv φ (flipCoord b l t) := by
  cases b
  · exact ⟨h, fun t => rfl⟩
  · have hd : ∀ t, HasDerivAt (fun t => l' - φ (l - t)) (deriv φ (l - t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => l - t) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub l
      have h2 := ((h.hasDerivAt (l - t)).comp t h1).const_sub l'
      have e : -(deriv φ (l - t) * -1) = deriv φ (l - t) := by ring
      rw [e] at h2
      exact h2
    refine ⟨⟨contDiff_const.sub (h.contDiff.comp (contDiff_const.sub contDiff_id)), fun t => ?_,
      fun y => ?_⟩, fun t => (hd t).deriv⟩
    · show 0 < deriv (fun t => l' - φ (l - t)) t
      rw [(hd t).deriv]
      exact h.deriv_pos _
    · obtain ⟨u, hu⟩ := h.surjective (l' - y)
      exact ⟨l - u, by show l' - φ (l - (l - u)) = y; rw [sub_sub_cancel, hu, sub_sub_cancel]⟩

/-- The reflection of a rescaled tangle is the reflection rescaled by the conjugated
rescaling. -/
theorem IsRescalingVia.flip {f g : ℝ → ℝ} (h : T.IsRescalingVia T' f g) (fx fz : Bool) :
    (T.flip fx fz).IsRescalingVia (T'.flip fx fz)
      (fun x => flipCoord fx T'.width (f (flipCoord fx T.width x)))
      (fun z => flipCoord fz T'.height (g (flipCoord fz T.height z))) := by
  refine IsRescalingVia.of_forall (h.diffeo_fst.flipCoord_conj fx _ _).1
    (h.diffeo_snd.flipCoord_conj fz _ _).1 ?_ ?_ ?_ ?_ (fun i t => ?_) (fun j t => ?_)
  · cases fx
    · exact h.fst_zero
    · show T'.width - f (T.width - 0) = 0
      rw [sub_zero, h.fst_width, sub_self]
  · cases fx
    · exact h.fst_width
    · show T'.width - f (T.width - T.width) = T'.width
      rw [sub_self, h.fst_zero, sub_zero]
  · cases fz
    · exact h.snd_zero
    · show T'.height - g (T.height - 0) = 0
      rw [sub_zero, h.snd_height, sub_self]
  · cases fz
    · exact h.snd_height
    · show T'.height - g (T.height - T.height) = T'.height
      rw [sub_self, h.snd_zero, sub_zero]
  · show flipPoint fx fz T'.width T'.height (T'.arc i t) = _
    rw [h.arc_eq i t]
    show _ = (flipCoord fx T'.width (f (flipCoord fx T.width (flipCoord fx T.width _))), _,
      flipCoord fz T'.height (g (flipCoord fz T.height (flipCoord fz T.height _))))
    rw [flipCoord_flipCoord, flipCoord_flipCoord]
    rfl
  · show flipPoint fx fz T'.width T'.height (T'.circle j t) = _
    rw [h.circle_eq j t]
    show _ = (flipCoord fx T'.width (f (flipCoord fx T.width (flipCoord fx T.width _))), _,
      flipCoord fz T'.height (g (flipCoord fz T.height (flipCoord fz T.height _))))
    rw [flipCoord_flipCoord, flipCoord_flipCoord]
    rfl

/-- The reflections of the tangles of a smooth family form a smooth family. -/
theorem IsSmoothFamily.flip {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (fx fz : Bool) :
    IsSmoothFamily fun s => (F s).flip fx fz := by
  refine ⟨hF.1, hF.2.1, fun i => ?_, fun j => ?_⟩
  · have e : (fun p : ℝ × ℝ => ((F p.1).flip fx fz).arc i p.2) = fun p : ℝ × ℝ =>
        flipPoint fx fz (F 0).width (F 0).height ((F p.1).arc i p.2) := by
      funext p
      show flipPoint fx fz (F p.1).width (F p.1).height _ = _
      rw [hF.1, hF.2.1]
    rw [e]
    exact contDiff_flipPoint_comp fx fz _ _ (hF.2.2.1 i)
  · have e : (fun p : ℝ × ℝ => ((F p.1).flip fx fz).circle j p.2) = fun p : ℝ × ℝ =>
        flipPoint fx fz (F 0).width (F 0).height ((F p.1).circle j p.2) := by
      funext p
      show flipPoint fx fz (F p.1).width (F p.1).height _ = _
      rw [hF.1, hF.2.1]
    rw [e]
    exact contDiff_flipPoint_comp fx fz _ _ (hF.2.2.2 j)

end Isotopy

/-! ### Changes of parametrisation in products -/

section Congr

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB a c}

/-- A tangle whose arcs are the arcs of another one in another order, and whose closed curves
are those of the other, differs from it by a change of parametrisation. -/
theorem isReparam_of_perm (σ : Equiv.Perm (Fin a)) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t = T.arc i t)
    (hcirc : ∀ j t, T'.circle j t = T.circle j t) : T.IsReparam T' :=
  ⟨σ, Equiv.refl _, fun _ t => t, fun _ t => t, IsReparamVia.of_forall hw hh
    (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t ht => harc i t ht⟩)
    (fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => hcirc j t⟩)⟩

/-- A tensor product stays one when its factors and the product are changed by changes of
parametrisation. -/
theorem IsTensor.of_isReparam (h : IsTensor T₁ T₂ T) (h₁ : T₁.IsReparam T₁')
    (h₂ : T₂.IsReparam T₂') (h' : T.IsReparam T') : IsTensor T₁' T₂' T' :=
  (isTensor_iff_of_eq h₁.width_eq h₁.height_eq h₁.orientedCarrier_eq.symm h₂.width_eq
    h₂.height_eq h₂.orientedCarrier_eq.symm h'.width_eq h'.height_eq
    h'.orientedCarrier_eq.symm).1 h

end Congr

/-! ### The elementary tangles -/

/-- One vertical strand stays the same when left and right are exchanged. -/
theorem flip_false_strands_singleton (fx s : Bool) :
    (strands [s]).flip fx false = strands [s] := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  obtain ⟨i, hi⟩ := i
  have h0 : i = 0 := by simpa using hi
  subst h0
  show flipPoint fx false (strands [s]).width (strands [s]).height
    (Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s t) = Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s t
  rw [strands_singleton_width]
  refine Prod.ext ?_ rfl
  show flipCoord fx 1 (1 / 2 + ((0 : ℕ) : ℝ)) = 1 / 2 + ((0 : ℕ) : ℝ)
  cases fx <;> norm_num [flipCoord]

/-- One vertical strand is reversed when top and bottom are exchanged. -/
theorem flip_true_strands_singleton (fx s : Bool) :
    (strands [s]).flip fx true = strands [!s] := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  obtain ⟨i, hi⟩ := i
  have h0 : i = 0 := by simpa using hi
  subst h0
  show flipPoint fx true (strands [s]).width (strands [s]).height
    (Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s t) = Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 (!s) t
  rw [strands_singleton_width]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show flipCoord fx 1 (1 / 2 + ((0 : ℕ) : ℝ)) = 1 / 2 + ((0 : ℕ) : ℝ)
    cases fx <;> norm_num [flipCoord]
  · show (1 : ℝ) - (Curve.strand _ 1 s t).2.2 = (Curve.strand _ 1 (!s) t).2.2
    cases s <;> simp [Curve.strand]

/-- A reflected arch: the arch run backwards when left and right are exchanged, and the arch
of the other kind when top and bottom are exchanged. -/
theorem flipPoint_bendArc (fx fz top : Bool) (t : ℝ) :
    flipPoint fx fz 2 1 (Curve.bendArc (1 / 2) 1 top t) =
      Curve.bendArc (1 / 2) 1 (top != fz) (if fx then 1 - t else t) := by
  cases fx <;> cases fz <;> cases top <;>
    simp [flipPoint, flipCoord, Curve.bendArc, Curve.smoothStep_one_sub,
      Curve.smoothHump_one_sub] <;> ring

/-- A cap with left and right exchanged, or not, is a cap. -/
theorem flip_false_cap (fx r : Bool) : (cap r).flip fx false = cap (r != fx) := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  show flipPoint fx false 2 1 (Curve.bendArc (1 / 2) 1 false (if r then t else 1 - t)) =
    Curve.bendArc (1 / 2) 1 false (if (r != fx) then t else 1 - t)
  rw [flipPoint_bendArc]
  cases fx <;> cases r <;> simp

/-- A cap with top and bottom exchanged is a cup. -/
theorem flip_true_cap (fx r : Bool) : (cap r).flip fx true = cup (r != fx) := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  show flipPoint fx true 2 1 (Curve.bendArc (1 / 2) 1 false (if r then t else 1 - t)) =
    Curve.bendArc (1 / 2) 1 true (if (r != fx) then t else 1 - t)
  rw [flipPoint_bendArc]
  cases fx <;> cases r <;> simp

/-- A cup with left and right exchanged, or not, is a cup. -/
theorem flip_false_cup (fx r : Bool) : (cup r).flip fx false = cup (r != fx) := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  show flipPoint fx false 2 1 (Curve.bendArc (1 / 2) 1 true (if r then t else 1 - t)) =
    Curve.bendArc (1 / 2) 1 true (if (r != fx) then t else 1 - t)
  rw [flipPoint_bendArc]
  cases fx <;> cases r <;> simp

/-- A cup with top and bottom exchanged is a cap. -/
theorem flip_true_cup (fx r : Bool) : (cup r).flip fx true = cap (r != fx) := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  show flipPoint fx true 2 1 (Curve.bendArc (1 / 2) 1 true (if r then t else 1 - t)) =
    Curve.bendArc (1 / 2) 1 false (if (r != fx) then t else 1 - t)
  rw [flipPoint_bendArc]
  cases fx <;> cases r <;> simp

/-- A sideways strand in the box of width `2` with left and right exchanged. -/
theorem flipPoint_true_false_crossArc (a d e t : ℝ) :
    flipPoint true false 2 1 (Curve.crossArc a d e t) = Curve.crossArc (2 - a) (-d) e t := by
  simp only [flipPoint, flipCoord, Curve.crossArc, if_true, Bool.false_eq_true, if_false,
    Prod.mk.injEq, and_true]
  ring

/-- A sideways strand in the box of height `1` with top and bottom exchanged. -/
theorem flipPoint_false_true_crossArc (a d e t : ℝ) :
    flipPoint false true 2 1 (Curve.crossArc a d e t) = Curve.crossArc (a + d) (-d) e (1 - t) := by
  simp only [flipPoint, flipCoord, Curve.crossArc, if_true, Bool.false_eq_true, if_false,
    Curve.smoothStep_one_sub, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- A sideways strand in the box of width `2` and height `1` turned upside down in the plane of
the drawing. -/
theorem flipPoint_true_true_crossArc (a d e t : ℝ) :
    flipPoint true true 2 1 (Curve.crossArc a d e t) =
      Curve.crossArc (2 - a - d) d e (1 - t) := by
  simp only [flipPoint, flipCoord, Curve.crossArc, if_true, Curve.smoothStep_one_sub,
    Prod.mk.injEq, and_true]
  constructor <;> ring

/-- A crossing turned upside down in the plane of the drawing is the same crossing with both
strands reversed. -/
theorem flip_true_true_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).flip true true = crossing pos (!up₀) (!up₁) := by
  refine ext_of rfl rfl (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩) (fun j => j.elim0)
  · show flipPoint true true 2 1 (Curve.crossArc (1 / 2) 1 (crossSign pos)
      (if up₀ then t else 1 - t)) = Curve.crossArc (1 / 2) 1 (crossSign pos)
        (if (!up₀) then t else 1 - t)
    rw [flipPoint_true_true_crossArc]
    cases up₀ <;> norm_num
  · show flipPoint true true 2 1 (Curve.crossArc (3 / 2) (-1) (-crossSign pos)
      (if up₁ then t else 1 - t)) = Curve.crossArc (3 / 2) (-1) (-crossSign pos)
        (if (!up₁) then t else 1 - t)
    rw [flipPoint_true_true_crossArc]
    cases up₁ <;> norm_num

/-- A crossing with left and right exchanged is the opposite crossing, with the two strands
exchanged. -/
theorem flip_true_false_crossing_isReparam (pos up₀ up₁ : Bool) :
    ((crossing pos up₀ up₁).flip true false).IsReparam (crossing (!pos) up₁ up₀) := by
  refine isReparam_of_perm (Equiv.swap 0 1) rfl rfl
    (Fin.forall_fin_two.2 ⟨fun t _ => ?_, fun t _ => ?_⟩) (fun j => j.elim0)
  · show Curve.crossArc (3 / 2) (-1) (-crossSign (!pos)) (if up₀ then t else 1 - t) =
      flipPoint true false 2 1 (Curve.crossArc (1 / 2) 1 (crossSign pos)
        (if up₀ then t else 1 - t))
    rw [flipPoint_true_false_crossArc, crossSign_not, neg_neg]
    norm_num
  · show Curve.crossArc (1 / 2) 1 (crossSign (!pos)) (if up₁ then t else 1 - t) =
      flipPoint true false 2 1 (Curve.crossArc (3 / 2) (-1) (-crossSign pos)
        (if up₁ then t else 1 - t))
    rw [flipPoint_true_false_crossArc, crossSign_not]
    norm_num

/-- A crossing with top and bottom exchanged is the opposite crossing, with the two strands
exchanged and reversed. -/
theorem flip_false_true_crossing_isReparam (pos up₀ up₁ : Bool) :
    ((crossing pos up₀ up₁).flip false true).IsReparam (crossing (!pos) (!up₁) (!up₀)) := by
  refine isReparam_of_perm (Equiv.swap 0 1) rfl rfl
    (Fin.forall_fin_two.2 ⟨fun t _ => ?_, fun t _ => ?_⟩) (fun j => j.elim0)
  · show Curve.crossArc (3 / 2) (-1) (-crossSign (!pos)) (if (!up₀) then t else 1 - t) =
      flipPoint false true 2 1 (Curve.crossArc (1 / 2) 1 (crossSign pos)
        (if up₀ then t else 1 - t))
    rw [flipPoint_false_true_crossArc, crossSign_not, neg_neg]
    cases up₀ <;> norm_num
  · show Curve.crossArc (1 / 2) 1 (crossSign (!pos)) (if (!up₁) then t else 1 - t) =
      flipPoint false true 2 1 (Curve.crossArc (3 / 2) (-1) (-crossSign pos)
        (if up₁ then t else 1 - t))
    rw [flipPoint_false_true_crossArc, crossSign_not]
    cases up₁ <;> norm_num

end TangleB
