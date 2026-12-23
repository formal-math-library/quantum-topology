import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section

open Set

namespace LinkStacking

variable (F : Type*) [TopologicalSpace F]

/-- The vertical shift `(x, s) ↦ (x, e(e⁻¹(s) + c))` of `F × (-1,1)`, where
`e = orderIsoIooNegOneOne ℝ : ℝ ≃o (-1,1)`; a homeomorphism, inverse to the shift by `-c`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
def shift (c : ℝ) : F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1 where
  toFun p := (p.1, orderIsoIooNegOneOne ℝ ((orderIsoIooNegOneOne ℝ).symm p.2 + c))
  invFun p := (p.1, orderIsoIooNegOneOne ℝ ((orderIsoIooNegOneOne ℝ).symm p.2 - c))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk ((orderIsoIooNegOneOne ℝ).continuous.comp
    (((orderIsoIooNegOneOne ℝ).symm.continuous.comp continuous_snd).add continuous_const))
  continuous_invFun := continuous_fst.prodMk ((orderIsoIooNegOneOne ℝ).continuous.comp
    (((orderIsoIooNegOneOne ℝ).symm.continuous.comp continuous_snd).sub continuous_const))

/-- The shifts by `t c`, `t ∈ [0,1]`, form an ambient isotopy from the identity of `F × (-1,1)`
to the shift by `c`: every stage is a homeomorphism.

See more: Przytycki–Sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem homotopicWith_shift (c : ℝ) :
    (ContinuousMap.id (F × Ioo (-1 : ℝ) 1)).HomotopicWith
      ((shift F c : F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1) : C(_, _))
      (fun f => ∃ e : F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1, ⇑e = ⇑f) :=
  ⟨{ toFun := fun q => shift F ((q.1 : ℝ) * c) q.2
     continuous_toFun := (continuous_snd.fst).prodMk ((orderIsoIooNegOneOne ℝ).continuous.comp
       (((orderIsoIooNegOneOne ℝ).symm.continuous.comp continuous_snd.snd).add
         ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
     map_zero_left := fun p => by simp [shift]
     map_one_left := fun p => by simp
     prop' := fun t => ⟨shift F ((t : ℝ) * c), rfl⟩ }⟩

/-- The image `e(L)` of a framed link under a homeomorphism `e`: its annuli composed with `e`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
def push {M : Type*} [TopologicalSpace M] (e : M ≃ₜ M) (L : FramedLink M) : FramedLink M where
  ι := L.ι
  toFun k := (e : C(M, M)).comp (L.toFun k)
  injective _ _ h := L.injective (e.injective h)

/-- The ribbon of `e(L)` is the image under `e` of the ribbon of `L`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem ribbon_push {M : Type*} [TopologicalSpace M] (e : M ≃ₜ M) (L : FramedLink M) :
    (push e L).ribbon = e '' L.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

/-- A framed link is isotopic to its image under a shift.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem isotopic_push_shift (c : ℝ) (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    L.Isotopic (push (shift F c) L) :=
  ⟨_, homotopicWith_shift F c, (ribbon_push (shift F c) L).symm⟩

/-- The thickened annuli of a framed link in `F × (-1,1)` stay in a band `|e⁻¹(s)| ≤ b`: they are
finitely many images of the compact `S¹ × [0,1] × [0,1]`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem exists_bound (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ b : ℝ, ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2| ≤ b := by
  let g : L.ι → C(Circle × unitInterval × unitInterval, ℝ) := fun k =>
    ⟨fun x => (orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2,
      (orderIsoIooNegOneOne ℝ).symm.continuous.comp (continuous_snd.comp (L.toFun k).continuous)⟩
  refine ⟨∑ k, ‖g k‖, fun k x => ?_⟩
  calc |(orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2| = ‖g k x‖ := rfl
    _ ≤ ‖g k‖ := (g k).norm_coe_le_norm x
    _ ≤ ∑ k, ‖g k‖ :=
      Finset.single_le_sum (f := fun k => ‖g k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

/-- Every framed link in `F × (-1,1)` is isotopic to one whose thickened annuli lie wholly in
`F × (0,1)`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem exists_isotopic_above (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ L' : FramedLink (F × Ioo (-1 : ℝ) 1), L.Isotopic L' ∧
      ∀ k x, 0 < ((L'.toFun k x).2 : ℝ) := by
  obtain ⟨b, hb⟩ := exists_bound F L
  set z := (orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩
  refine ⟨push (shift F (b + |z| + 1)) L, isotopic_push_shift F _ L, fun k x => ?_⟩
  have h1 := (abs_le.1 (hb k x)).1
  have h2 := le_abs_self z
  have key : z < (orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2 + (b + |z| + 1) := by linarith
  have := (OrderIso.symm_apply_lt (orderIsoIooNegOneOne ℝ)).1 key
  exact this

/-- Every framed link in `F × (-1,1)` is isotopic to one whose thickened annuli lie wholly in
`F × (-1,0)`.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem exists_isotopic_below (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ L' : FramedLink (F × Ioo (-1 : ℝ) 1), L.Isotopic L' ∧
      ∀ k x, ((L'.toFun k x).2 : ℝ) < 0 := by
  obtain ⟨b, hb⟩ := exists_bound F L
  set z := (orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩
  refine ⟨push (shift F (-(b + |z| + 1))) L, isotopic_push_shift F _ L, fun k x => ?_⟩
  have h1 := (abs_le.1 (hb k x)).2
  have h2 := neg_abs_le z
  have key : (orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2 + -(b + |z| + 1) < z := by linarith
  have := (OrderIso.lt_symm_apply (orderIsoIooNegOneOne ℝ)).1 key
  exact this

/-- The union of two framed links whose thickened annuli do not meet: the components of both.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
def union {M : Type*} [TopologicalSpace M] (L₁ L₂ : FramedLink M)
    (h : ∀ k₁ k₂ x y, L₁.toFun k₁ x ≠ L₂.toFun k₂ y) : FramedLink M where
  ι := L₁.ι ⊕ L₂.ι
  toFun := Sum.elim L₁.toFun L₂.toFun
  injective := by
    rintro ⟨k | k, x⟩ ⟨k' | k', y⟩ hxy
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@L₁.injective (k, x) (k', y) hxy)
      rfl
    · exact absurd hxy (h _ _ _ _)
    · exact absurd hxy.symm (h _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@L₂.injective (k, x) (k', y) hxy)
      rfl

/-- The ribbon of the union is the union of the ribbons.

See more: przytycki-sikora.
Catalogue: none; auxiliary to qt-def-kauffman-bracket-skein-algebra. -/
theorem ribbon_union {M : Type*} [TopologicalSpace M] (L₁ L₂ : FramedLink M)
    (h : ∀ k₁ k₂ x y, L₁.toFun k₁ x ≠ L₂.toFun k₂ y) :
    (union L₁ L₂ h).ribbon = L₁.ribbon ∪ L₂.ribbon := by
  ext x
  constructor
  · rintro ⟨k | k, θ, s, rfl⟩
    · exact Or.inl ⟨k, θ, s, rfl⟩
    · exact Or.inr ⟨k, θ, s, rfl⟩
  · rintro (⟨k, θ, s, rfl⟩ | ⟨k, θ, s, rfl⟩)
    · exact ⟨Sum.inl k, θ, s, rfl⟩
    · exact ⟨Sum.inr k, θ, s, rfl⟩

end LinkStacking
