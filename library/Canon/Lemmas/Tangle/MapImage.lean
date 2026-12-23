/-
Images of tangles under smooth maps of space that are embeddings along the tangle, and products
of such images.
-/
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.ProductWords

/-!
# Tangles carried by a map of space

A smooth map `Φ` of `ℝ³` need not be a diffeomorphism, nor preserve the box of a tangle `T`, for
`Φ ∘ T` to be a tangle in the same box: it is enough that `Φ` is injective on the image of `T`,
does not annihilate its velocities, keeps its interior points in the open box and fixes its end
points.  This file sets up these images and shows that a smooth family of such maps is a
fixed-end isotopy, and that the images of the factors of a product form a product again.

## Main definitions and results

* `TangleB.IsCarriedBy T Φ`, `TangleB.IsCarriedBy.image`: the conditions on `Φ`, and the tangle
  `Φ ∘ T`.
* `TangleB.IsCarriedBy.orientedCarrier_image`: its oriented image.
* `TangleB.fixedEndIsotopic_image`: a smooth family of maps that carry `T`, starting at the
  identity, gives a fixed-end isotopy from `T` to its image.
* `TangleB.IsProduct.isCarriedBy`, `TangleB.IsProduct.image`: a map that carries the lower factor
  of a product and whose translate carries the upper factor carries the product, and the three
  images form a product.
* `TangleB.IsProduct.exists_fixedEndIsotopic_image`: the version for families.
* `TangleB.IsProduct.exists_endPoint_eq_add`, `TangleB.IsProduct.exists_endPoint_eq_sub`: the end
  points of the two factors of a product on their common line.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The points of the arcs at the parameters of `[0, 1]` are points of the tangle. -/
theorem arc_mem_carrier (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arc i t ∈ T.carrier :=
  Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)

/-- The points of the closed curves are points of the tangle. -/
theorem circle_mem_carrier (T : TangleB a c) (j : Fin c) (t : ℝ) : T.circle j t ∈ T.carrier :=
  Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- `T.IsCarriedBy Φ`: the smooth map `Φ` of `ℝ³` carries the tangle `T` to a tangle in the same
box with the same end points.  The map is injective on the image of `T`, it annihilates no
velocity of `T`, it sends the points of `T` in the open box into the open box, and it fixes the
end points of the arcs. -/
structure IsCarriedBy (T : TangleB a c) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ T.carrier
  fderiv_ne_zero : ∀ q ∈ T.orientedCarrier, fderiv ℝ Φ q.1 q.2 ≠ 0
  mem_openBox : ∀ p ∈ T.carrier, p ∈ openBox T.width T.height → Φ p ∈ openBox T.width T.height
  arc_zero : ∀ i, Φ (T.arc i 0) = T.arc i 0
  arc_one : ∀ i, Φ (T.arc i 1) = T.arc i 1

namespace IsCarriedBy

variable {T : TangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The velocity of the composition of a smooth curve with a smooth map. -/
theorem deriv_comp (h : T.IsCarriedBy Φ) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => Φ (γ s)) t = fderiv ℝ Φ (γ t) (deriv γ t) := by
  have h1 : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (γ t)) (γ t) :=
    ((h.contDiff.differentiable (by simp)) _).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv

/-- The image of a tangle under a map that carries it: all arcs and closed curves are composed
with the map. -/
def image (h : T.IsCarriedBy Φ) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := Φ (T.arc i t)
  circle j t := Φ (T.circle j t)
  arc_contDiff i := h.contDiff.comp (T.arc_contDiff i)
  circle_contDiff j := h.contDiff.comp (T.circle_contDiff j)
  circle_periodic j t := by
    change Φ (T.circle j (t + 1)) = Φ (T.circle j t)
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht := by
    rw [h.deriv_comp (T.arc_contDiff i)]
    have := h.fderiv_ne_zero _ (T.mem_orientedCarrier_arc i ht one_pos)
    rwa [one_smul] at this
  circle_deriv_ne_zero j t := by
    rw [h.deriv_comp (T.circle_contDiff j)]
    have := h.fderiv_ne_zero _ (T.mem_orientedCarrier_circle j t one_pos)
    rwa [one_smul] at this
  arc_injective i i' t ht t' ht' heq :=
    T.arc_injective i i' t ht t' ht'
      (h.injOn (T.arc_mem_carrier i ht) (T.arc_mem_carrier i' ht') heq)
  circle_injective j j' t ht t' ht' heq :=
    T.circle_injective j j' t ht t' ht'
      (h.injOn (T.circle_mem_carrier j t) (T.circle_mem_carrier j' t') heq)
  arc_ne_circle i j t ht t' heq :=
    T.arc_ne_circle i j t ht t'
      (h.injOn (T.arc_mem_carrier i ht) (T.circle_mem_carrier j t') heq)
  arc_mem_openBox i t ht :=
    h.mem_openBox _ (T.arc_mem_carrier i (Ioo_subset_Icc_self ht)) (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t :=
    h.mem_openBox _ (T.circle_mem_carrier j t) (T.circle_mem_openBox j t)
  arc_zero_mem i := by
    rw [h.arc_zero i]
    exact T.arc_zero_mem i
  arc_one_mem i := by
    rw [h.arc_one i]
    exact T.arc_one_mem i

@[simp] theorem image_width (h : T.IsCarriedBy Φ) : h.image.width = T.width := rfl

@[simp] theorem image_height (h : T.IsCarriedBy Φ) : h.image.height = T.height := rfl

@[simp] theorem image_arc (h : T.IsCarriedBy Φ) (i : Fin a) (t : ℝ) :
    h.image.arc i t = Φ (T.arc i t) := rfl

@[simp] theorem image_circle (h : T.IsCarriedBy Φ) (j : Fin c) (t : ℝ) :
    h.image.circle j t = Φ (T.circle j t) := rfl

/-- The velocities of the arcs of the image. -/
theorem deriv_image_arc (h : T.IsCarriedBy Φ) (i : Fin a) (t : ℝ) :
    deriv (h.image.arc i) t = fderiv ℝ Φ (T.arc i t) (deriv (T.arc i) t) :=
  h.deriv_comp (T.arc_contDiff i) t

/-- The velocities of the closed curves of the image. -/
theorem deriv_image_circle (h : T.IsCarriedBy Φ) (j : Fin c) (t : ℝ) :
    deriv (h.image.circle j) t = fderiv ℝ Φ (T.circle j t) (deriv (T.circle j) t) :=
  h.deriv_comp (T.circle_contDiff j) t

/-- The oriented image of the image of a tangle is the image of its oriented image under the
map and its derivative. -/
theorem orientedCarrier_image (h : T.IsCarriedBy Φ) :
    h.image.orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (Φ q.1, fderiv ℝ Φ q.1 q.2)) ''
        T.orientedCarrier := by
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨(T.arc i t, k • deriv (T.arc i) t), Or.inl ⟨i, t, ht, k, hk, rfl⟩, ?_⟩
      rw [deriv_image_arc]
      simp only [map_smul]
      rfl
    · refine ⟨(T.circle j t, k • deriv (T.circle j) t), Or.inr ⟨j, t, k, hk, rfl⟩, ?_⟩
      rw [deriv_image_circle]
      simp only [map_smul]
      rfl
  · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, rfl⟩
    · refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [deriv_image_arc]
      simp only [map_smul]
      rfl
    · refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [deriv_image_circle]
      simp only [map_smul]
      rfl

end IsCarriedBy

/-- **A family of maps that carry a tangle is a fixed-end isotopy.**  Let `H u`, `u ∈ ℝ`, be a
jointly smooth family of maps of `ℝ³` that is the identity on `T` for `u = 0` and carries `T`
for all `u ∈ [0, 1]`.  Then `T` is fixed-end isotopic to its image under `H 1`. -/
theorem fixedEndIsotopic_image (T : TangleB a c) {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)) (h0 : ∀ p ∈ T.carrier, H 0 p = p)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u)) :
    T.FixedEndIsotopic (hc 1 ⟨zero_le_one, le_rfl⟩).image := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → TangleB a c, F = fun s => (hc _ (hσ s)).image := ⟨_, rfl⟩
  have hFw : ∀ s, (F s).width = T.width := fun s => by rw [hF]; rfl
  have hFh : ∀ s, (F s).height = T.height := fun s => by rw [hF]; rfl
  have hFarc : ∀ s i t, (F s).arc i t = H (Real.smoothTransition s) (T.arc i t) :=
    fun s i t => by rw [hF]; rfl
  have hFcirc : ∀ s j t, (F s).circle j t = H (Real.smoothTransition s) (T.circle j t) :=
    fun s j t => by rw [hF]; rfl
  refine ⟨F, IsSmoothFamily.of_forall (fun s => (hFw s).trans (hFw 0).symm)
    (fun s => (hFh s).trans (hFh 0).symm) (fun i => ?_) (fun j => ?_),
    HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => (F p.1).arc i p.2) =
        fun p : ℝ × ℝ => H (Real.smoothTransition p.1) (T.arc i p.2) :=
      funext fun p => hFarc _ _ _
    rw [e]
    exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.arc_contDiff i).comp contDiff_snd))
  · have e : (fun p : ℝ × ℝ => (F p.1).circle j p.2) =
        fun p : ℝ × ℝ => H (Real.smoothTransition p.1) (T.circle j p.2) :=
      funext fun p => hFcirc _ _ _
    rw [e]
    exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.circle_contDiff j).comp contDiff_snd))
  · rw [hFarc, hFarc, (hc _ (hσ s)).arc_zero, (hc _ (hσ 0)).arc_zero]
  · rw [hFarc, hFarc, (hc _ (hσ s)).arc_one, (hc _ (hσ 0)).arc_one]
  · refine isReparam_of_eqOn (hFw 0).symm (hFh 0).symm (fun i t ht => ?_) (fun j t => ?_)
    · rw [hFarc, Real.smoothTransition.zero, h0 _ (T.arc_mem_carrier i ht)]
    · rw [hFcirc, Real.smoothTransition.zero, h0 _ (T.circle_mem_carrier j t)]
  · refine isReparam_of_eqOn (hFw 1) (hFh 1) (fun i t ht => ?_) (fun j t => ?_)
    · rw [hFarc, Real.smoothTransition.one]
      rfl
    · rw [hFcirc, Real.smoothTransition.one]
      rfl

/-! ### Products -/

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- In a product, an end point of the upper factor on its bottom line is, moved up, an end point
of the lower factor, at the other end of an arc: where an arc of the upper factor starts, an arc
of the lower factor ends, and conversely. -/
theorem IsProduct.exists_endPoint_eq_add (h : IsProduct S₁ S₂ T) (i : Fin a₁) (b : Bool)
    (hz : (S₁.endPoint (i, b)).2.2 = 0) :
    ∃ i', S₂.endPoint (i', !b) = S₁.endPoint (i, b) + (0, 0, S₂.height) := by
  obtain ⟨-, -, hy, -⟩ := S₁.endPoint_mem_endLines (i, b)
  have hp : S₁.endPoint (i, b) = ((S₁.endPoint (i, b)).1, 0, 0) := Prod.ext rfl (Prod.ext hy hz)
  have hq : S₁.endPoint (i, b) + (0, 0, S₂.height) = ((S₁.endPoint (i, b)).1, 0, S₂.height) := by
    rw [hp]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [hq]
  cases b
  · obtain ⟨i', hi'⟩ := (h.exists_arc_one_iff _).2 ⟨i, by rw [← S₁.endPoint_false, ← hp]⟩
    exact ⟨i', by rw [Bool.not_false, S₂.endPoint_true, hi']⟩
  · obtain ⟨i', hi'⟩ := (h.exists_arc_zero_iff _).2 ⟨i, by rw [← S₁.endPoint_true, ← hp]⟩
    exact ⟨i', by rw [Bool.not_true, S₂.endPoint_false, hi']⟩

/-- In a product, an end point of the lower factor on its top line is, moved down, an end point
of the upper factor, at the other end of an arc. -/
theorem IsProduct.exists_endPoint_eq_sub (h : IsProduct S₁ S₂ T) (i : Fin a₂) (b : Bool)
    (hz : (S₂.endPoint (i, b)).2.2 = S₂.height) :
    ∃ i', S₁.endPoint (i', !b) = S₂.endPoint (i, b) - (0, 0, S₂.height) := by
  obtain ⟨-, -, hy, -⟩ := S₂.endPoint_mem_endLines (i, b)
  have hp : S₂.endPoint (i, b) = ((S₂.endPoint (i, b)).1, 0, S₂.height) :=
    Prod.ext rfl (Prod.ext hy hz)
  have hq : S₂.endPoint (i, b) - (0, 0, S₂.height) = ((S₂.endPoint (i, b)).1, 0, 0) := by
    rw [hp]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [hq]
  cases b
  · obtain ⟨i', hi'⟩ := (h.exists_arc_zero_iff _).1 ⟨i, by rw [← S₂.endPoint_false, ← hp]⟩
    exact ⟨i', by rw [Bool.not_false, S₁.endPoint_true, hi']⟩
  · obtain ⟨i', hi'⟩ := (h.exists_arc_one_iff _).1 ⟨i, by rw [← S₂.endPoint_true, ← hp]⟩
    exact ⟨i', by rw [Bool.not_true, S₁.endPoint_false, hi']⟩

/-- A point of a tangle carried by a map lies in the open box together with its image, or it is
an end point of an arc, on one of the two end lines, and is fixed by the map. -/
theorem IsCarriedBy.mem_openBox_or_eq (h : T.IsCarriedBy Φ) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    (p ∈ openBox T.width T.height ∧ Φ p ∈ openBox T.width T.height) ∨
      (p ∈ endLines T.width T.height ∧ Φ p = p) := by
  have hp' := hp
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact Or.inr ⟨T.arc_zero_mem i, h.arc_zero i⟩
    · rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1]
        exact Or.inr ⟨T.arc_one_mem i, h.arc_one i⟩
      · exact Or.inl ⟨T.arc_mem_openBox i t ⟨h0, h1⟩,
          h.mem_openBox _ hp' (T.arc_mem_openBox i t ⟨h0, h1⟩)⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl ⟨T.circle_mem_openBox j t, h.mem_openBox _ hp' (T.circle_mem_openBox j t)⟩

/-- The derivative of a map conjugated by a translation. -/
theorem fderiv_conj_add (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (v x : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => Φ (p + v) - v) x = fderiv ℝ Φ (x + v) := by
  rw [fderiv_sub_const, fderiv_comp_add_right]

/-- **A map that carries the factors of a product carries the product.**  If `Φ` carries the
lower factor and the conjugate of `Φ` by the translation by the height of the lower factor
carries the upper factor, then `Φ` carries every product of the two. -/
theorem IsProduct.isCarriedBy (h : IsProduct S₁ S₂ T) (h₂ : S₂.IsCarriedBy Φ)
    (h₁ : S₁.IsCarriedBy fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) :
    T.IsCarriedBy Φ := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ × ℝ, v = (0, 0, S₂.height) := ⟨_, rfl⟩
  rw [← hv] at h₁
  have hw₁ : S₁.width = T.width := h.width_left.symm
  have hw₂ : S₂.width = T.width := h.width_right.symm
  have hh : T.height = S₁.height + S₂.height := h.height_eq
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  have hcar : ∀ p, p ∈ T.carrier ↔ p ∈ S₂.carrier ∨ p - v ∈ S₁.carrier := by
    intro p
    rw [h.carrier_eq, mem_union, ← hv]
    refine or_congr Iff.rfl ⟨?_, fun hq => ⟨p - v, hq, sub_add_cancel p v⟩⟩
    rintro ⟨q, hq, rfl⟩
    rwa [add_sub_cancel_right]
  -- the two kinds of points
  have low : ∀ p ∈ S₂.carrier, (p ∈ openBox T.width T.height ∧ Φ p ∈ openBox T.width T.height ∧
      (Φ p).2.2 < S₂.height) ∨ (Φ p = p ∧ p.2.2 ≤ S₂.height ∧ (p.2.2 = 0 ∨ p.2.2 = S₂.height)) := by
    intro p hp
    rcases h₂.mem_openBox_or_eq hp with ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6⟩ |
      ⟨⟨-, -, -, a4⟩, e⟩
    · exact Or.inl ⟨⟨a1, hw₂ ▸ a2, a3, a4, a5, by linarith⟩,
        ⟨b1, hw₂ ▸ b2, b3, b4, b5, by linarith⟩, b6⟩
    · refine Or.inr ⟨e, ?_, a4⟩
      rcases a4 with a4 | a4 <;> linarith
  have up : ∀ p, p - v ∈ S₁.carrier → (p ∈ openBox T.width T.height ∧
      Φ p ∈ openBox T.width T.height ∧ S₂.height < (Φ p).2.2) ∨
      (Φ p = p ∧ S₂.height ≤ p.2.2 ∧ (p.2.2 = S₂.height ∨ p.2.2 = T.height)) := by
    intro p hp
    have e1 : p - v + v = p := sub_add_cancel p v
    have z1 : (p - v).2.2 = p.2.2 - S₂.height := by rw [hv]; rfl
    have x1 : (p - v).1 = p.1 := by rw [hv]; simp
    have y1 : (p - v).2.1 = p.2.1 := by rw [hv]; simp
    have z2 : (Φ p - v).2.2 = (Φ p).2.2 - S₂.height := by rw [hv]; rfl
    have x2 : (Φ p - v).1 = (Φ p).1 := by rw [hv]; simp
    have y2 : (Φ p - v).2.1 = (Φ p).2.1 := by rw [hv]; simp
    rcases h₁.mem_openBox_or_eq hp with ⟨⟨a1, a2, a3, a4, a5, a6⟩, hb⟩ | ⟨⟨-, -, -, a4⟩, e⟩
    · rw [e1] at hb
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
      rw [x1] at a1 a2
      rw [y1] at a3 a4
      rw [z1] at a5 a6
      rw [x2] at b1 b2
      rw [y2] at b3 b4
      rw [z2] at b5 b6
      exact Or.inl ⟨⟨a1, hw₁ ▸ a2, a3, a4, by linarith, by linarith⟩,
        ⟨b1, hw₁ ▸ b2, b3, b4, by linarith, by linarith⟩, by linarith⟩
    · rw [e1] at e
      have e' : Φ p = p := by
        have := congrArg (fun q => q + v) e
        simpa using this
      rw [z1] at a4
      refine Or.inr ⟨e', ?_, ?_⟩
      · rcases a4 with a4 | a4 <;> linarith
      · rcases a4 with a4 | a4
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
  refine ⟨h₂.contDiff, fun p hp p' hp' heq => ?_, fun q hq => ?_, fun p hp hbox => ?_,
    fun i => ?_, fun i => ?_⟩
  · rcases (hcar p).1 hp with hp | hp <;> rcases (hcar p').1 hp' with hp' | hp'
    · exact h₂.injOn hp hp' heq
    · rcases low p hp with ⟨-, -, a⟩ | ⟨a, a', -⟩ <;> rcases up p' hp' with ⟨-, -, b⟩ | ⟨b, b', -⟩
      · rw [heq] at a
        linarith
      · rw [heq, b] at a
        linarith
      · rw [← heq, a] at b
        linarith
      · rw [← a, heq, b]
    · rcases up p hp with ⟨-, -, a⟩ | ⟨a, a', -⟩ <;> rcases low p' hp' with ⟨-, -, b⟩ | ⟨b, b', -⟩
      · rw [heq] at a
        linarith
      · rw [heq, b] at a
        linarith
      · rw [← heq, a] at b
        linarith
      · rw [← a, heq, b]
    · have := h₁.injOn hp hp' (by simp only [sub_add_cancel, heq])
      simpa using this
  · rcases h.mem_orientedCarrier_iff.1 (show (q.1, q.2) ∈ T.orientedCarrier from hq) with hq | hq
    · exact h₂.fderiv_ne_zero _ hq
    · have := h₁.fderiv_ne_zero _ (hv ▸ hq)
      rwa [fderiv_conj_add, sub_add_cancel] at this
  · rcases (hcar p).1 hp with hp | hp
    · rcases low p hp with ⟨-, a, -⟩ | ⟨a, -, -⟩
      · exact a
      · rwa [a]
    · rcases up p hp with ⟨-, a, -⟩ | ⟨a, -, -⟩
      · exact a
      · rwa [a]
  · have hz := (T.arc_zero_mem i).2.2.2
    rcases (hcar _).1 (T.arc_mem_carrier i (t := 0) ⟨le_rfl, zero_le_one⟩) with hp | hp
    · rcases low _ hp with ⟨⟨-, -, -, -, a5, a6⟩, -, -⟩ | ⟨a, -, -⟩
      · rcases hz with hz | hz <;> linarith
      · exact a
    · rcases up _ hp with ⟨⟨-, -, -, -, a5, a6⟩, -, -⟩ | ⟨a, -, -⟩
      · rcases hz with hz | hz <;> linarith
      · exact a
  · have hz := (T.arc_one_mem i).2.2.2
    rcases (hcar _).1 (T.arc_mem_carrier i (t := 1) ⟨zero_le_one, le_rfl⟩) with hp | hp
    · rcases low _ hp with ⟨⟨-, -, -, -, a5, a6⟩, -, -⟩ | ⟨a, -, -⟩
      · rcases hz with hz | hz <;> linarith
      · exact a
    · rcases up _ hp with ⟨⟨-, -, -, -, a5, a6⟩, -, -⟩ | ⟨a, -, -⟩
      · rcases hz with hz | hz <;> linarith
      · exact a

/-- **The images of the factors of a product form a product.**  If `Φ` carries the lower factor
and the product, and the conjugate of `Φ` by the translation by the height of the lower factor
carries the upper factor, then the image of the product is a product of the images of the
factors. -/
theorem IsProduct.image (h : IsProduct S₁ S₂ T) (h₂ : S₂.IsCarriedBy Φ)
    (h₁ : S₁.IsCarriedBy fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
    (hT : T.IsCarriedBy Φ) : IsProduct h₁.image h₂.image hT.image := by
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  refine ⟨h.1, h.2.1, h.2.2.1, fun x w => ?_, ?_⟩
  · have e0 : ((x, 0, 0) : ℝ × ℝ × ℝ) + (0, 0, S₂.height) = (x, 0, S₂.height) := by simp
    rw [h₁.orientedCarrier_image, h₂.orientedCarrier_image]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hqc : q.1 ∈ S₁.carrier := S₁.mem_carrier_iff_exists.2 ⟨q.2, hq⟩
      rcases h₁.mem_openBox_or_eq hqc with ⟨-, -, -, -, -, b5, -⟩ | ⟨-, b⟩
      · rw [e1] at b5
        exact absurd b5 (lt_irrefl _)
      · rw [b] at e1
        have hq' : ((x, 0, 0), q.2) ∈ S₁.orientedCarrier := by rw [← e1]; exact hq
        refine ⟨((x, 0, S₂.height), q.2), (h.ends_iff x q.2).1 hq', ?_⟩
        have e3 : Φ (x, 0, S₂.height) = (x, 0, S₂.height) := by
          have := congrArg (fun p => p + (0, 0, S₂.height)) b
          simp only [sub_add_cancel] at this
          rw [e1, e0] at this
          exact this
        rw [fderiv_conj_add, e1, e0] at e2
        exact Prod.ext e3 e2
    · rintro ⟨q, hq, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hqc : q.1 ∈ S₂.carrier := S₂.mem_carrier_iff_exists.2 ⟨q.2, hq⟩
      rcases h₂.mem_openBox_or_eq hqc with ⟨-, -, -, -, -, -, b6⟩ | ⟨-, b⟩
      · rw [e1] at b6
        exact absurd b6 (lt_irrefl _)
      · rw [b] at e1
        have e1' : q.1 = (x, 0, S₂.height) := e1
        have hq' : ((x, 0, S₂.height), q.2) ∈ S₂.orientedCarrier := by rw [← e1']; exact hq
        refine ⟨((x, 0, 0), q.2), (h.ends_iff x q.2).2 hq', ?_⟩
        have e3 : Φ (x, 0, S₂.height) = (x, 0, S₂.height) := by rw [← e1']; exact b
        refine Prod.ext ?_ ?_
        · show Φ ((x, 0, 0) + (0, 0, S₂.height)) - (0, 0, S₂.height) = (x, 0, 0)
          rw [e0, e3]
          exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        · show fderiv ℝ (fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) (x, 0, 0) q.2 = w
          rw [fderiv_conj_add, e0, ← e1']
          exact e2
  · rw [hT.orientedCarrier_image, h₁.orientedCarrier_image, h₂.orientedCarrier_image,
      h.orientedCarrier_eq_union, image_union, image_image, image_image]
    congr 1
    refine image_congr fun q _ => ?_
    refine Prod.ext ?_ ?_
    · show Φ (q.1 + (0, 0, S₂.height)) = Φ (q.1 + (0, 0, S₂.height)) - (0, 0, S₂.height) +
        (0, 0, S₂.height)
      rw [sub_add_cancel]
    · show fderiv ℝ Φ (q.1 + (0, 0, S₂.height)) q.2 =
        fderiv ℝ (fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) q.1 q.2
      rw [fderiv_conj_add]

/-- **A family of maps that carry the factors of a product.**  Let `H u`, `u ∈ ℝ`, be a jointly
smooth family of maps of `ℝ³`, the identity for `u = 0`, such that for `u ∈ [0, 1]` the map
`H u` carries the lower factor and its conjugate by the translation by the height of the lower
factor carries the upper factor.  Then the product is fixed-end isotopic to a product of the
images of the factors under `H 1`, which are fixed-end isotopic to the factors. -/
theorem IsProduct.exists_fixedEndIsotopic_image (h : IsProduct S₁ S₂ T)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)) (h0 : ∀ p, H 0 p = p)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u))
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) :
    ∃ T' : TangleB a c, T.FixedEndIsotopic T' ∧
      S₁.FixedEndIsotopic (h₁ 1 ⟨zero_le_one, le_rfl⟩).image ∧
      S₂.FixedEndIsotopic (h₂ 1 ⟨zero_le_one, le_rfl⟩).image ∧
      IsProduct (h₁ 1 ⟨zero_le_one, le_rfl⟩).image (h₂ 1 ⟨zero_le_one, le_rfl⟩).image T' := by
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) := fun u hu =>
    h.isCarriedBy (h₂ u hu) (h₁ u hu)
  have hH₁ : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) =>
      H p.1 (p.2 + (0, 0, S₂.height)) - (0, 0, S₂.height)) :=
    (hH.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub contDiff_const
  exact ⟨(hT 1 ⟨zero_le_one, le_rfl⟩).image, fixedEndIsotopic_image T hH (fun p _ => h0 p) hT,
    fixedEndIsotopic_image S₁ hH₁ (fun p _ => by simp only [h0, add_sub_cancel_right]) h₁,
    fixedEndIsotopic_image S₂ hH (fun p _ => h0 p) h₂,
    h.image (h₂ 1 ⟨zero_le_one, le_rfl⟩) (h₁ 1 ⟨zero_le_one, le_rfl⟩)
      (hT 1 ⟨zero_le_one, le_rfl⟩)⟩

end Product

end TangleB
